import ComplexFiberBundle.Geometry.HodgeVariation.GaugeCartanAdjoint
import ComplexFiberBundle.Geometry.HodgeVariation.DolbeaultSemisimple
import ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
import ComplexFiberBundle.Geometry.HodgeVariation.ChartAdjointAction
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate
open NonlinearHodge.PaperGeometry
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.Algebra.SemisimpleAdjointCovering
open NzLean.Algebra.CompactFormPolarRetraction
open ComplexFiberBundle.Algebra.LieGroups CartanConjugation
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open private k_invariant k_ad_invariant ksym opMulApp opOneApp kaddL kaddR ksmulL ksmulR
  knegR in_aut aut_product from ComplexFiberBundle.Algebra.LieGroups.CompactFormPolarRetraction

namespace CompactAdjoint
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem killing_equiv (B : E →L[ℂ] Op E) (C : E → E)
    (hp : ∀ x : E, x ≠ 0 → 0 < (kForm B x (-C x)).re) :
    ∃ P : E ≃ₗ[ℂ] (E →ₗ[ℂ] ℂ), ∀ x y, P x y = kForm B x y := by
  let T : E →ₗ[ℂ] (E →ₗ[ℂ] ℂ) :=
    { toFun := fun x => {
        toFun := kForm B x
        map_add' := kaddR B x
        map_smul' := fun c y => ksmulR B c x y }
      map_add' := fun x y => LinearMap.ext (kaddL B x y)
      map_smul' := fun c x => LinearMap.ext (ksmulL B c x) }
  have hi : Function.Injective T := by
    intro x y he
    apply sub_eq_zero.mp
    by_contra hn
    have h := hp _ hn
    have hz : kForm B (x-y) (-C (x-y)) = 0 := by
      change T (x-y) (-C (x-y)) = 0
      rw [map_sub,he,sub_self]
      rfl
    rw [hz,Complex.zero_re] at h
    exact lt_irrefl _ h
  have hr : Module.finrank ℂ E = Module.finrank ℂ (E →ₗ[ℂ] ℂ) :=
    (show Module.finrank ℂ (Module.Dual ℂ E) = Module.finrank ℂ E from
      Subspace.dual_finrank_eq).symm
  exact ⟨LinearEquiv.ofInjectiveOfFinrankEq T hi hr,fun _ _ => rfl⟩

theorem killing_coords (B : E →L[ℂ] Op E) (x y : E) :
    kForm B x y = ∑ k, (Module.finBasis ℂ E).coord k (B x (B y ((Module.finBasis ℂ E) k))) := by
  change LinearMap.trace ℂ E (B x * B y).toLinearMap = _
  rw [LinearMap.trace_eq_matrix_trace ℂ (Module.finBasis ℂ E),Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  exact LinearMap.toMatrix_apply (Module.finBasis ℂ E) (Module.finBasis ℂ E)
    (B x * B y).toLinearMap i i

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [SMulCommClass ℝ ℂ E] [SMulCommClass ℂ ℝ E]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ (Op E)]

private theorem unitary_commutes {B : E →L[ℂ] Op E} {U : Submodule ℝ E}
    (u : RealForm B U) {T : Op E} (ha : T ∈ automorphisms B)
    (hu : u.metric.gram T = 1) (x : E) : u.sigma (T x) = T (u.sigma x) := by
  obtain ⟨ht,R,_,htr,hrt⟩ := ha
  have h : u.metric.dag T = R := by
    change u.metric.dag T * T = 1 at hu
    calc
      u.metric.dag T = u.metric.dag T * (T * R) := by rw [htr,mul_one]
      _ = R := by rw [← mul_assoc,hu,one_mul]
  have he := u.adjoint_formula T R ht htr hrt (T x)
  rw [h,← opMulApp R T,hrt,opOneApp] at he
  have hh := congrArg (fun z => T (u.sigma z)) he
  change T (u.sigma x) = T (u.sigma (u.sigma (R (u.sigma (T x))))) at hh
  rw [u.sigma_invol,← opMulApp T R,htr,opOneApp] at hh
  exact hh.symm

/-- Transport a compact real form by a bracket automorphism making the
given compact group unitary. The conjugation is real-linear in the
original coordinates and commutes with the prescribed group action. -/
theorem invariant_conjugation {B : E →L[ℂ] Op E} {U : Submodule ℝ E}
    (u : RealForm B U) (K : Set (Op E)) (hk : IsCompact K) (h1 : (1 : Op E) ∈ K)
    (hm : ∀ k ∈ K, ∀ l ∈ K, k * l ∈ K) (ha : K ⊆ identityAut B) :
    ∃ C : E →L[ℝ] E, (∀ x, C (Complex.I • x) = -(Complex.I • C x)) ∧
      (∀ x, C (C x) = x) ∧
      (∀ x y, C (B x y) = B (C x) (C y)) ∧
      (∀ x y, kForm B (C x) (C y) = conj (kForm B x y)) ∧
      (∀ x, x ≠ 0 → 0 < (kForm B x (-C x)).re) ∧
      ∀ T ∈ K, ∀ x, C (T x) = T (C x) := by
  obtain ⟨a,ha',b,hab,hba,hk'⟩ := compactConjugation u K hk h1 hm ha
  have aa := in_aut ha'
  have pa := aa.1
  have pb : Preserves B b := by
    obtain ⟨_,c,hc,hac,_⟩ := aa
    have e : b = c := by
      calc
        b = b * (a*c) := by rw [hac,mul_one]
        _ = c := by rw [← mul_assoc,hba,one_mul]
    exact e.symm ▸ hc
  have ba : b ∈ automorphisms B := ⟨pb,a,pa,hba,hab⟩
  have ab (x : E) : a (b x) = x := by rw [← opMulApp,hab,opOneApp]
  have ba' (x : E) : b (a x) = x := by rw [← opMulApp,hba,opOneApp]
  let C := (a.restrictScalars ℝ).comp (u.sigma.comp (b.restrictScalars ℝ))
  have ce (x : E) : C x = a (u.sigma (b x)) := rfl
  refine ⟨C,?_,?_,?_,?_,?_,?_⟩
  · intro x
    rw [ce,ce,map_smul b,u.sigma_I,map_neg a,map_smul a]
  · intro x
    rw [ce,ce,ba',u.sigma_invol,ab]
  · intro x y
    rw [ce,ce,ce,pb x y,u.sigma_bracket,pa]
  · intro x y
    rw [ce,ce,k_invariant pa hab hba,← u.conjugate_killing,k_invariant pb hba hab]
  · intro x hx
    have hbx : b x ≠ 0 := by
      intro he
      apply hx
      exact (ab x).symm.trans ((congrArg a he).trans (map_zero a))
    rw [← k_invariant pb hba hab x (-C x),map_neg b,ce,ba',knegR]
    exact u.metric.pos (b x) hbx
  · intro T hT x
    have ht := aut_product (aut_product ba (in_aut (ha hT))) aa
    have he := unitary_commutes u ht (hk' T hT) (b x)
    simp only [opMulApp,ab] at he
    rw [ce,ce,he,ab]

end CompactAdjoint

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
