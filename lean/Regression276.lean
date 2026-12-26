import CrossTest

/- These two regression tests are independent of the upper-bound proof.
   Neither the supplied sample masks nor these tests are imported by Bound276. -/
namespace FullPlanes.Cross.Examples

def full : Probe := ⟨true,0,⟨0,0,0⟩,#[]⟩
def possible23 : Probe := ⟨false,0,⟨0,0,0⟩,#[⟨1,0,0⟩]⟩
def blocked23 : Probe := ⟨false,0,⟨1,0,0⟩,#[⟨1,0,0⟩]⟩

-- One 24 and eleven 23s allow 277. Losing a single 23 changes the outcome.
def threshold (p : Probe) : Bool :=
  let qs := full :: p :: List.replicate 10 possible23
  drain qs (qs.map amount).sum

theorem boundary : threshold possible23 = false ∧ threshold blocked23 = true := by
  native_decide

-- The two fixed-plane triples in rows 21 and 22 of the C++ residual audit.
-- Orient the first coordinate of the bit array along the original y axis.
def section3 (b : Nat) : Packs :=
  let a := face 0x4080c0009880104402120012a00011204060
  let c := face 0x240145002400092088028800a0003500050
  part (extra (fix1 0 a) (fix0 0 (face b)) (fix2T 1 c)) 3

def example23 := packs 12 0x18041002428000300a108840400011024a00
def midCell := packs 12 (2^(4*12+6))

theorem collinear : NoThreeInCube.Collinear (8,0,11) (4,3,6) (0,6,1) := by
  decide +kernel

theorem twoBoards :
    let before := section3 0x14880090300003009600048820006500060
    let after := section3 0x14180090a00003009600048820006500060
    clear before example23 = true ∧ clear after example23 = false ∧
    clear before midCell = true ∧ clear after midCell = false ∧
    clear example23 midCell = false := by
  native_decide

#check boundary
#check collinear
#check twoBoards
end FullPlanes.Cross.Examples
