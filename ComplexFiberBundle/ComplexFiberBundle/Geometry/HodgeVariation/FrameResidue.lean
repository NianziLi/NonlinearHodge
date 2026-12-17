import ComplexFiberBundle.Geometry.HodgeVariation.ComplexPeriodFrame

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


theorem coordinate_residue (ξ : E) (z : Two k) :
    residue π b ξ (logToDol (π b) z) =
      complexCotangentEquiv (Polarized.theta π b ξ (complexCotangentEquiv.symm z)) := by
  have h := periodCotangentTheta_real π b ξ
    (horizontalCoordinates X (periodMatrixParts (π b)).2 (complexCotangentEquiv.symm z))
  exact congrArg Prod.snd ((residue_eq π b ξ _).trans h)

include hπ hπ' hy hy' hn in
theorem change_residue (ξ : E) (w : Two k) :
    D₀ (residue π b ξ w) = residue π' b ξ (D₀ w) := by
  have hu : IsUnit (periodMatrixParts (π b)).2 := ⟨Y,hy.symm⟩
  obtain ⟨z,rfl⟩ := (logToDol_bijective _ hu).2 w
  apply complexCotangentEquiv.symm.injective
  rw [logToDol_change Y Y' T (π b) (π' b) hy hy',coordinate_residue π b,
    coordinate_residue π' b,dolFrame_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply,logFrame_apply]
  exact (change_twist Y Y' T π π' b hπ hπ' hy hy' hn ξ (complexCotangentEquiv.symm z)).2.1

include hπ hπ' hy hy' hn in
theorem change_horizontal (ξ : E) (w v : Two k) (t : ℂ) (ht : t ≠ 0) :
    horizontal π b ξ w t v ↔ horizontal π' b ξ (D₀ w) t (D₀ v) := by
  rw [horizontal_iff π b ξ hπ w ht,horizontal_iff π' b ξ hπ' _ ht,
    ← change_residue π π' b Y Y' T hπ hπ' hy hy' hn,(D₀).injective.eq_iff]

include hπ hπ' hy hy' hn in
theorem change_residual_lift (ξ : E) (w : Two k) (Z Z' : ℂ → Two k)
    (hZ : ContinuousAt Z 0) (hZ' : ContinuousAt Z' 0)
    (hw : ∀ t : ℂ, t ≠ 0 → horizontal π b ξ w t (Z t))
    (hw' : ∀ t : ℂ, t ≠ 0 → horizontal π' b ξ (D₀ w) t (Z' t)) :
    ∀ t, D₀ (Z t) = Z' t := by
  rw [unique_lift π b ξ hπ w Z hZ hw,unique_lift π' b ξ hπ' _ Z' hZ' hw']
  exact fun _ => change_residue π π' b Y Y' T hπ hπ' hy hy' hn ξ w

include hn hs in
theorem change_polarized (hp : polarizedNear π b S) : polarizedNear π' b S' := by
  filter_upwards [hn,hp] with y h p
  obtain ⟨a,a',ha,ha',h⟩ := h
  obtain ⟨d,hd,hc⟩ := p
  rw [show d = a from Units.ext (hd.symm.trans ha)] at hc
  refine ⟨a',ha',⟨?_,?_⟩⟩
  · intro z w
    obtain ⟨v,rfl⟩ := T.surjective z
    obtain ⟨u,rfl⟩ := T.surjective w
    rw [← h,← h,hs,hs,hc.symm]
  · intro z hz
    obtain ⟨v,rfl⟩ := T.surjective z
    rw [← h,hs]
    exact hc.pos v (by intro he; apply hz; rw [he,map_zero])

include hπ hπ' hy hy' hn hs in
theorem change_orthogonal (hp : polarizedNear π b S) (ξ : E) (z a : C) :
    Orthogonal π b S z ξ a ↔ Orthogonal π' b S' (logs T z) ξ (logs T a) := by
  rw [orthogonal_iff π b S Y hπ hy hp,
    orthogonal_iff π' b S' Y' hπ' hy' (change_polarized π π' b T S S' hn hs hp),
    ← change_correction Y Y' T π π' b hπ hπ' hy hy' hn,(logs T).injective.eq_iff]

end ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
end
