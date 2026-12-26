import Lean
import Bound276

/- State the result without any reference to planes, masks, or computations. -/
def OrdinaryCubeBound (n b : Nat) : Prop :=
  ∀ S : List (Int × Int × Int), S.Nodup →
    (∀ p ∈ S, (0 ≤ p.1 ∧ p.1 < (n:Int)) ∧
      (0 ≤ p.2.1 ∧ p.2.1 < (n:Int)) ∧ (0 ≤ p.2.2 ∧ p.2.2 < (n:Int))) →
    (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → q ≠ r → p ≠ r →
      ¬ ((q.1 - p.1)*(r.2.1 - p.2.1) = (q.2.1 - p.2.1)*(r.1 - p.1) ∧
         (q.2.1 - p.2.1)*(r.2.2 - p.2.2) = (q.2.2 - p.2.2)*(r.2.1 - p.2.1) ∧
         (q.2.2 - p.2.2)*(r.1 - p.1) = (q.1 - p.1)*(r.2.2 - p.2.2))) →
    S.length ≤ b

theorem boundInCoordinates : OrdinaryCubeBound 12 276 := FullPlanes.a12_le_276

#check boundInCoordinates
#print axioms FullPlanes.assemble276
#print axioms FullPlanes.verifiedPool12
#print axioms FullPlanes.Cross.scan276
#print axioms boundInCoordinates

-- No extra assumptions, including sorryAx. The two finite evaluations and
-- their consequences may additionally use the Lean 4.24 native_decide bridge.
run_cmd do
  let base := #[`propext, `Classical.choice, `Quot.sound]
  let native := base ++ #[`Lean.ofReduceBool, `Lean.trustCompiler]
  let logical := #[`FullPlanes.masks_complete, `FullPlanes.catalog24_correct,
    `FullPlanes.near_complete, `FullPlanes.normalized, `FullPlanes.badLines_safe,
    `FullPlanes.Cross.near_mem, `FullPlanes.Cross.full_mem, `FullPlanes.Cross.clear_ok,
    `FullPlanes.Cross.ruled_bound, `FullPlanes.Cross.ruled_sound,
    `FullPlanes.Cross.eliminate_sound, `FullPlanes.Cross.run_sound, `FullPlanes.assemble276]
  let checked := #[`FullPlanes.verifiedPool12, `FullPlanes.Cross.scan276,
    `FullPlanes.a12_le_276, `boundInCoordinates]
  for nm in logical ++ checked do
    unless (← Lean.getEnv).contains nm do throwError "Missing declaration {nm}"
    let ax ← Lean.collectAxioms nm
    let allow := if logical.contains nm then base else native
    for a in ax do
      unless allow.contains a do throwError "Unexpected axiom {a} in {nm}"
    Lean.logInfo m!"Axiom check passed for {nm}"
