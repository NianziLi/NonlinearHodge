import ComplexFiberBundle.Geometry.PeriodMaps.TConnectionUniqueness
import ComplexFiberBundle.Geometry.PeriodMaps.TConnectionLocal

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.TConnection

open LocalSheaf Flat RelativeDifferential ZeroHiggs
open ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurve

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)
  {V : Opens S}

variable {t : S → ℂ} {a a' : Logarithms hf V} {α : LocalForms hf a}
    {α' : LocalForms hf a'} {c c' : BasicCocycle hf V}

variable (family : SmoothProjectiveCurves f)

theorem class_equal_near {F : Cech.Coeff X ℂ} (cg : CompareGerms F F)
    (u v : Cech.Cocycle F (preOpen hf.continuous V)) (s : V)
    (e : openGerm hf.continuous F V (GeometricLeray.comparison cg (Cech.cl u)) s.property =
      openGerm hf.continuous F V (GeometricLeray.comparison cg (Cech.cl v)) s.property) :
    ∃ U : Opens S, s.val ∈ U ∧ ∃ i : U ≤ V,
      Cech.cl (Cech.shrink (pre_le hf.continuous i) u) =
      Cech.cl (Cech.shrink (pre_le hf.continuous i) v) := by
  obtain ⟨U,h,i,j,k⟩ := (openGerms_equal hf.continuous _ _ _ _).mp e
  refine ⟨U,h,i,?_⟩
  rw [comparison_res,comparison_res] at k
  exact (GeometricLeray.comparison_bijective cg).injective k

def formsRes {U : Opens S} (i : U ≤ V) (a : Logarithms hf V) (α : LocalForms hf a) :
    LocalForms hf (logRes hf i a) := fun j =>
  Omega.res (inf_le_inf_right _ (pre_le hf.continuous i)) (α j)

theorem formsRes_coeff {U : Opens S} (i : U ≤ V) (j : a.I)
    (x : X) (d : Projection D E f x) (z : X)
    (hz : z ∈ preOpen hf.continuous U) (hj : z ∈ a.patch j) :
    (formsRes hf i a α j).coeff x d z = (α j).coeff x d z := by
  classical
  have h : z ∈ preOpen hf.continuous U ⊓ (logRes hf i a).patch j := ⟨hz,hj⟩
  simp only [formsRes,Omega.res,ite_eq_left h]

theorem compatible_res {U : Opens S} (i : U ≤ V) (e : Compatible hf t a α) :
    Compatible hf t (logRes hf i a) (formsRes hf i a α) := by
  intro j k x d z hz hj hk hd
  rw [formsRes_coeff hf i k x d z hz hk,formsRes_coeff hf i j x d z hz hj]
  exact e j k x d z (pre_le hf.continuous i hz) hj hk hd

def resolves_res {U : Opens S} (i : U ≤ V) (P : Resolves hf t a α c) :
    Resolves hf t (logRes hf i a) (formsRes hf i a α) (flatRes hf i c) where
  r := P.r
  sub := P.sub
  h := P.h
  hol j z hz := P.hol j z (pre_le hf.continuous i hz)
  dh j x d z hz hj hd := by
    rw [formsRes_coeff hf i _ x d z hz (P.sub _ hj)]
    exact P.dh j x d z (pre_le hf.continuous i hz) hj hd
  val j k z hz := P.val j k z (pre_le hf.continuous i hz)

variable [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

include surj dim in
/-- Equality of both holomorphic germs implies gauge equivalence on
a common refinement after shrinking on the base. -/
theorem local_gauge_unique (ht : Parameter E V t)
    (e : Compatible hf t a α) (P : Resolves hf t a α c) (Q : Resolves hf t a' α' c')
    (s : V) (ea : (lineClass hf a).val s = (lineClass hf a').val s)
    (ec : (flatClass hf family c).val s = (flatClass hf family c').val s) :
    ∃ U : Opens S, s.val ∈ U ∧ ∃ i : U ≤ V,
      GaugeRelated hf t (logRes hf i a) (formsRes hf i a α)
        (logRes hf i a') (formsRes hf i a' α') := by
  have e₁ (a : Logarithms hf V) :
      (lineClass hf a).val s =
      openGerm hf.continuous _ V (GeometricLeray.comparison (oxCompare D) (Cech.cl a)) s.property :=
    congrArg (fun l => l.val s) ((oxSections E D hf V).apply_symm_apply
      (continuousEta hf.continuous _ _ _))
  have e₂ (c : BasicCocycle hf V) :
      scalarMap E (productsOfCurve family) s.val ((flatClass hf family c).val s) =
      openGerm hf.continuous _ V
        (GeometricLeray.comparison (invCoeff_germs f (analyticCoordinates E)) (Cech.cl c)) s.property :=
    congrArg (fun l => l.val s) ((flatEquiv E family V).apply_symm_apply
      (continuousEta hf.continuous _ _ _))
  obtain ⟨U,hu,i,h⟩ := class_equal_near hf (oxCompare D) a a' s
    ((e₁ a).symm.trans (ea.trans (e₁ a')))
  obtain ⟨W,hw,j,k⟩ := class_equal_near hf (invCoeff_germs f (analyticCoordinates E)) c c' s
    ((e₂ c).symm.trans ((congrArg (scalarMap E (productsOfCurve family) s.val) ec).trans (e₂ c')))
  let l : U ⊓ W ≤ V := inf_le_left.trans i
  have ht' : Parameter E (U ⊓ W) t := fun _ hz => ht _ (l hz)
  refine ⟨U ⊓ W,⟨hu,hw⟩,l,gauge_unique hf surj dim family ht' (compatible_res hf l e)
    (resolves_res hf l P) (resolves_res hf l Q) ?_ ?_⟩
  · exact congrArg (Cech.restrict (R := oxCoeff D X)
      (pre_le hf.continuous (show U ⊓ W ≤ U from inf_le_left))) h
  · exact congrArg (Cech.restrict (R := basic E f)
      (pre_le hf.continuous (show U ⊓ W ≤ W from inf_le_right))) k

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.TConnection
end
