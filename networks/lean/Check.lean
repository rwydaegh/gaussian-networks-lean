import Networks
import Lean

/-!
Inventory the kernel declarations of every Networks module, including private
lemmas, generated proofs, definitions and declarations in other namespaces.
The module table identifies the owner even when names use other namespaces.
-/

open Lean

private def nameParts : Name → List Json
  | .anonymous => []
  | .str p s => nameParts p ++ [toJson s]
  | .num p n => nameParts p ++ [toJson n]

-- Macro-generated names may contain a string of digits. Quote all string
-- components to separate these from actual numeric components.
private def exportParts : Name → List String
  | .anonymous => []
  | .str p s => exportParts p ++ ["«" ++ s ++ "»"]
  | .num p n => exportParts p ++ [toString n]

private def declarationKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "thm"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "types"
  | .ctorInfo _ => "ctors"
  | .recInfo _ => "recs"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Networks).isPrefixOf mod do continue
    let rows := data.constants.qsort fun a b => Name.lt a.name b.name
    IO.println ("NETWORKS " ++ (Json.mkObj [
      ("module", toJson mod.toString), ("count", toJson rows.size)]).compress)
    for info in rows do
      let n := info.name
      if declarationKind info == "axiom" then
        throwError "disallowed declaration {n} in {mod}"
      let axs ← collectAxioms n
      for ax in axs do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "disallowed axiom {ax} in {n} from {mod}"
      let root := if Syntax.decodeNameLit ("`" ++ n.toString) == some n then n.toString
                  else String.intercalate "." (exportParts n)
      if Syntax.decodeNameLit ("`" ++ root) != some n then
        throwError "name fails export round trip: {n}"
      let statement ← if declarationKind info == "thm" && !n.isInternal then
          Elab.Command.liftTermElabM do
            return (← Meta.ppExpr info.type).pretty
        else pure ""
      IO.println ("NETWORKS " ++ (Json.mkObj [
        ("statement", toJson statement), ("root", toJson root),
        ("module", toJson mod.toString), ("name", toJson n.toString),
        ("unsafe", toJson info.isUnsafe), ("partial", toJson info.isPartial),
        ("parts", toJson (nameParts n)), ("kind", toJson (declarationKind info)),
        ("axioms", toJson (axs.map (·.toString)))]).compress)
