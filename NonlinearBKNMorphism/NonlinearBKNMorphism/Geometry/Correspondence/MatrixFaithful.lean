import NonlinearBKNMorphism.Geometry.ClassicalBundles.MatrixPrincipal
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.KoszulMalgrange
import Batteries.Tactic.OpenPrivate

/-!
# Faithful matrix and Lie algebra representations

The affine embedding records a matrix and its inverse. Projection to the
first block is faithful on the group. Differentiating inversion along
the exponential shows that on tangent vectors the second block is the
negative of the first.
-/

noncomputable section
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

open NonlinearBKNMorphism.Dolbeault NonlinearBKNMorphism.ClassicalBundles.Principal
open scoped Matrix.Norms.Elementwise
open private block block_forward block_ext product_forward from
  NonlinearBKNMorphism.Geometry.Correspondence.MatrixAmbient

/-- The forward matrix in the pair of ambient matrix coordinates. -/
def forwardBlock (n : ℕ) : (Slot n → ℂ) →L[ℂ] Square n :=
  (block true).toContinuousLinearMap

variable (G : ReductiveGroup)

/-- The matrix representation of the given closed subgroup. -/
def matrixRep (g : G.MatrixCarrier) : Square G.n :=
  forwardBlock G.n (G.embed g)

/-- The corresponding complex-linear representation of its Lie algebra. -/
def lieRep : G.Lie →L[ℂ] Square G.n :=
  (forwardBlock G.n).comp G.Lie.subtypeL

theorem matrixRep_one : G.matrixRep 1 = 1 := by
  change block true (entries (1 : LinearUnits G.n)) = 1
  rw [block_forward, Units.val_one, map_one]

theorem matrixRep_mul (g h : G.MatrixCarrier) :
    G.matrixRep (g * h) = G.matrixRep g * G.matrixRep h := by
  unfold matrixRep
  rw [G.embed_mul]
  exact product_forward (G.embed g) (G.embed h)

theorem matrixRep_unit (g : G.MatrixCarrier) : IsUnit (G.matrixRep g) := by
  refine ⟨⟨G.matrixRep g, G.matrixRep g⁻¹, ?_, ?_⟩, rfl⟩
  · rw [← G.matrixRep_mul, mul_inv_cancel, G.matrixRep_one]
  · rw [← G.matrixRep_mul, inv_mul_cancel, G.matrixRep_one]

theorem matrixRep_injective : Function.Injective G.matrixRep := by
  intro g h he
  change (show G.Points from g) = (show G.Points from h)
  apply Subtype.ext
  apply Units.ext
  apply LinearMap.toMatrixAlgEquiv'.injective
  rw [← block_forward, ← block_forward]
  exact he

theorem matrixExp_neg (a : G.Lie) : G.matrixExp (-a) = (G.matrixExp a)⁻¹ := by
  have h : G.matrixExp a * G.matrixExp (-a) = 1 := by
    simpa [G.matrixExp_zero] using G.matrixExp_line a 1 (-1)
  calc
    G.matrixExp (-a) = (G.matrixExp a)⁻¹ * (G.matrixExp a * G.matrixExp (-a)) :=
      (inv_mul_cancel_left _ _).symm
    _ = (G.matrixExp a)⁻¹ := by rw [h,mul_one]

/-- The differential of inversion at the identity swaps the two ambient
blocks and acts as minus the identity on the tangent subspace. -/
theorem swap_lie (a : G.Lie) : G.swapBlocks a.val = -a.val := by
  let N := -ContinuousLinearMap.id ℂ G.Lie
  have eq : G.swapBlocks ∘ G.ambientExp = G.ambientExp ∘ N := by
    funext b
    change G.swapBlocks (G.embed (G.matrixExp b)) = G.embed (G.matrixExp (-b))
    rw [G.matrixExp_neg, G.embed_inv]
  have dl := G.swapBlocks.hasFDerivAt.comp 0 G.ambientExp_deriv
  have he : HasFDerivAt G.ambientExp G.Lie.subtypeL (N 0) := by
    rw [map_zero]
    exact G.ambientExp_deriv
  have dr := he.comp 0 N.hasFDerivAt
  rw [eq] at dl
  exact DFunLike.congr_fun (dl.unique dr) a

theorem lieRep_injective : Function.Injective G.lieRep := by
  have back (a : G.Lie) : block false a.val = -G.lieRep a := by
    change block true (G.swapBlocks a.val) = -block true a.val
    rw [G.swap_lie, map_neg]
  intro a b he
  apply Subtype.ext
  apply block_ext
  · exact he
  · rw [back,back,he]

theorem lieRep_bracket (a b : G.Lie) :
    G.lieRep (bracket G.expFrame a b) = G.lieRep a * G.lieRep b - G.lieRep b * G.lieRep a := by
  change block true (bracket G.expFrame a b).val = _
  rw [G.bracket_commutator, map_sub]
  exact congrArg₂ (· - ·) (product_forward a.val b.val) (product_forward b.val a.val)

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
