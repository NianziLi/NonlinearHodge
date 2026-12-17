import ComplexFiberBundle.Geometry.HodgeVariation.FrameResidue
import ComplexFiberBundle.Geometry.HodgeVariation.ComplexFrameProjection

noncomputable section
open Filter Topology
open NonlinearHodge.PaperGeometry.PeriodCoordinates
open NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts

namespace ComplexFiberBundle.Geometry.PeriodMaps.CurveRank

variable {k : ℕ}
local notation "R" => (Fin k → ℝ)
local notation "H" => (R × R)
local notation "C" => Coordinates R
local notation "L" => FamilyEnd k

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (π π' : E → MarkedPeriodMatrix k) (b : E)
    (Y Y' : (FamilyEnd k)ˣ)
    (T : ((Fin k → ℝ) × (Fin k → ℝ)) ≃L[ℝ] ((Fin k → ℝ) × (Fin k → ℝ)))
    (S S' : ((Fin k → ℝ) × (Fin k → ℝ)) →L[ℝ] ((Fin k → ℝ) × (Fin k → ℝ)) →L[ℝ] ℝ)
local notation "X" => Prod.fst (periodMatrixParts (π b))
local notation "X'" => Prod.fst (periodMatrixParts (π' b))
local notation "F" => frame X Y X' Y' T
local notation "D₀" => dolFrame X Y X' Y' T

variable (hπ : DifferentiableAt ℂ π b) (hπ' : DifferentiableAt ℂ π' b)
    (hy : (periodMatrixParts (π b)).2 = Y.val) (hy' : (periodMatrixParts (π' b)).2 = Y'.val)
    (hn : ChangeNear T π π' b) (hs : ∀ e f, S' (T e) (T f) = S e f)


/-- All the local tensors and the independently characterized lifts in
a common base coordinate, allowing arbitrary real changes of marking. -/
structure OverlapLaw : Prop where
  flat_complex : ∀ a : ℂ, ∀ z, logFrame T (a • z) = a • logFrame T z
  dol_complex : ∀ a : ℂ, ∀ w, D₀ (a • w) = a • D₀ w
  transition : ∀ z, D₀ (logToDol (π b) z) = logToDol (π' b) (logFrame T z)
  components : ∀ z p,
    let w := D₀ (proj (π b) z,p)
    w.1 = proj (π' b) (logFrame T z) ∧ incl (π' b) w.2 = logFrame T (incl (π b) p)
  hodge_metric : ∀ e f, hodge X' Y' S' (T e) (T f) = hodge X Y S e f
  cotangent_metric : ∀ u v, metric X' Y' S' (F u) (F v) = metric X Y S u v
  potential_eq : ∀ z, potential π' S' b (logs T z) = potential π S b z
  complex_A : ∀ v, F (A Y v) = A Y' (F v)
  complex_B : ∀ v, F (B v) = B (F v)
  intertwines : ∀ v, F (beta Y v) = beta Y' (F v)
  inverse : ∀ v, F ((beta Y).symm v) = (beta Y').symm (F v)
  rees : ∀ ξ w, D₀ (residue π b ξ w) = residue π' b ξ (D₀ w)
  punctured : ∀ ξ w v t, t ≠ 0 →
    (horizontal π b ξ w t v ↔ horizontal π' b ξ (D₀ w) t (D₀ v))
  lift : ∀ ξ w (Z Z' : ℂ → Two k), ContinuousAt Z 0 → ContinuousAt Z' 0 →
    (∀ t, t ≠ 0 → horizontal π b ξ w t (Z t)) →
    (∀ t, t ≠ 0 → horizontal π' b ξ (D₀ w) t (Z' t)) →
    ∀ t, D₀ (Z t) = Z' t
  mixed : ∀ ξ z, logs T (correction π b Y ξ z) = correction π' b Y' ξ (logs T z)
  orthogonal : polarizedNear π b S → ∀ ξ z v,
    (Orthogonal π b S z ξ v ↔ Orthogonal π' b S' (logs T z) ξ (logs T v))
  gm : ∀ ξ z, D₀ (cotangentAntiholomorphicGM π b ξ z) =
    cotangentAntiholomorphicGM π' b ξ (logs T z)
  flat_difference : ∀ ξ z, F (difference π b ξ Y z) = difference π' b ξ Y' (logs T z)
  reconstruction : ∀ ξ (z : Two k),
    let w := logToDol (π b) z
    let w' := logToDol (π' b) (logFrame T z)
    let a := complexCotangentEquiv.symm z
    let θ' := complexCotangentEquiv.symm (residue π' b ξ w')
    let Δ' := difference π' b ξ Y' (logs T a)
    F (complexCotangentEquiv.symm (residue π b ξ w)) = θ' ∧
    D₀ (cotangentAntiholomorphicGM π b ξ a) = complexCotangentEquiv (B (A Y' θ')) ∧
    F (difference π b ξ Y a) = (2 * Real.sqrt 2) • (beta Y').symm θ' ∧
    F ((2 * Real.sqrt 2)⁻¹ • beta Y (difference π b ξ Y a)) = θ' ∧
    (2 * Real.sqrt 2)⁻¹ • beta Y' Δ' = θ'

include hπ hπ' hy hy' hn hs in
theorem overlap_law : OverlapLaw π π' b Y Y' T S S' := by
  have h := change_at Y Y' T π π' b hy hy' hn
  have twist := change_twist Y Y' T π π' b hπ hπ' hy hy' hn
  have gm (ξ : E) (z : C) :
      D₀ (cotangentAntiholomorphicGM π b ξ z) =
        cotangentAntiholomorphicGM π' b ξ (logs T z) := by
    apply complexCotangentEquiv.symm.injective
    rw [dolFrame_apply]
    exact (twist ξ z).2.2.1
  refine ⟨logFrame_smul T,dolFrame_smul X Y X' Y' T h,
    logToDol_change Y Y' T (π b) (π' b) hy hy',
    dolFrame_components X Y X' Y' T (π b) (π' b) rfl hy.symm rfl hy'.symm h,?_,frame_metric X Y X' Y' T S S' h hs,
    change_potential Y Y' T S S' π π' b hy hy' hn hs,frame_A X Y X' Y' T,
    frame_B X Y X' Y' T h,frame_beta X Y X' Y' T h,?_,
    change_residue π π' b Y Y' T hπ hπ' hy hy' hn,
    change_horizontal π π' b Y Y' T hπ hπ' hy hy' hn,
    change_residual_lift π π' b Y Y' T hπ hπ' hy hy' hn,
    change_correction Y Y' T π π' b hπ hπ' hy hy' hn,
    change_orthogonal π π' b Y Y' T S S' hπ hπ' hy hy' hn hs,gm,
    fun ξ z => (twist ξ z).1,?_⟩
  · intro e f
    rw [hodge,hodge,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      ← h,hs]
  · intro v
    apply (beta Y').injective
    rw [← frame_beta X Y X' Y' T h,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  · intro ξ z w w' a θ' Δ'
    have e : θ' = Polarized.theta π' b ξ (logs T a) := by
      unfold θ' w'
      rw [coordinate_residue,LinearEquiv.symm_apply_apply,logFrame_apply]
      rfl
    have e' : F (complexCotangentEquiv.symm (residue π b ξ w)) = θ' := by
      unfold w
      rw [coordinate_residue,LinearEquiv.symm_apply_apply,e]
      exact (twist ξ a).2.1
    have et := local_twist π' b ξ Y' hπ' hy' (logs T a)
    refine ⟨e',?_,?_,?_,?_⟩
    · rw [gm,e]
      exact et.2.1
    · rw [(twist ξ a).1,e]
      exact et.2.2.2.1
    · rw [map_smul,frame_beta X Y X' Y' T h,(twist ξ a).1,e]
      exact et.2.2.2.2
    · rw [e]
      exact et.2.2.2.2

end ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
end
