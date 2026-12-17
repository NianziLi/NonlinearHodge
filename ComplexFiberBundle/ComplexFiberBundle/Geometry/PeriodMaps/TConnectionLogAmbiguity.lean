import ComplexFiberBundle.Geometry.PeriodMaps.LogDifference
import ComplexFiberBundle.Geometry.PeriodMaps.TConnectionUniqueness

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

open ScalarHiggs

variable {t : S → ℂ} {U : Opens S} {ι : U ≤ V} {L : Line hf V}
    {a a' : Logarithms hf U}
    {R : RefinedLog hf ι L a} {R' : RefinedLog hf ι L a'}
    (C : Comparison hf R R') {β : UnitForms hf L}

include C in
theorem Comparison.change (e : LineConnection hf t L β) (i : C.I)
    (x : X) (d : Projection D E f x) (z : X) (hz : z ∈ preOpen hf.continuous U)
    (hi : z ∈ C.patch i) (hd : z ∈ d.c.source) :
    (refinedForms hf R' β (C.q i)).coeff x d z = (refinedForms hf R β (C.p i)).coeff x d z +
      t (f z) * d.deriv (C.g i) z := by
  apply sub_eq_iff_eq_add'.mp
  apply (op_frame_iff hf (α := refinedForms hf R β) (α' := refinedForms hf R' β)
    (t := t) d hd (C.hol i z hi) (C.p i) (C.q i)).mp
  intro v hv
  have he : uval ∘ expUnit ∘ C.g i = uval ∘ L.val (R.r (C.p i)) (R'.r (C.q i)) :=
    funext fun y => congrArg uval (C.exp i y)
  rw [he,C.exp,refinedOp hf R β _ d hz (C.left _ hi),refinedOp hf R' β _ d hz (C.right _ hi)]
  exact e _ _ x d z (pre_le hf.continuous ι hz) (R.sub _ (C.left _ hi))
    (R'.sub _ (C.right _ hi)) hd v hv

/-- Two logarithmic presentations of the same multiplicative
t-connection differ by an integral cocycle and a holomorphic gauge.
The proof constructs the cocycle on a common refinement. -/
theorem log_ambiguity (R : RefinedLog hf ι L a) (R' : RefinedLog hf ι L a')
    (e : LineConnection hf t L β) :
    ∃ n : IntegralCocycle hf U, GaugeRelated hf t
      (logPlus hf a n) (formsPlus hf a (refinedForms hf R β) n) a' (refinedForms hf R' β) := by
  classical
  obtain ⟨K⟩ := comparison_exists hf R R'
  let n := Comparison.integer hf K
  let A : Logarithms hf U :=
    { I := K.I
      patch := K.patch
      cover := K.cover
      val i j := a'.val (K.q i) (K.q j)
      reg i j z hz hi hj := a'.reg _ _ z hz (K.right _ hi) (K.right _ hj)
      cycle i j k z hz hi hj hk :=
        a'.cycle _ _ _ z hz (K.right _ hi) (K.right _ hj) (K.right _ hk) }
  let T : RefinedLog hf ι L A :=
    { r := fun i => R'.r (K.q i)
      sub := fun i => (K.right _).trans (R'.sub _)
      transition := fun i j z hz hi hj =>
        R'.transition _ _ z hz (K.right _ hi) (K.right _ hj) }
  have h (i : K.I) (x : X) (d : Projection D E f x) (z : X)
      (hz : z ∈ preOpen hf.continuous U) (hi : z ∈ K.patch i) :
      (refinedForms hf T β i).coeff x d z =
      (refinedForms hf R' β (K.q i)).coeff x d z := by
    have p : z ∈ preOpen hf.continuous U ⊓ A.patch i := ⟨hz,hi⟩
    have q : z ∈ preOpen hf.continuous U ⊓ a'.patch (K.q i) := ⟨hz,K.right i hi⟩
    simp only [refinedForms,Omega.res,ite_eq_left p,ite_eq_left q]
    rfl
  refine ⟨n,A,refinedForms hf T β,refined_compatible hf T e,
    ⟨⟨fun i => (K.p i,i),fun i _ hi => ⟨K.left _ hi,hi⟩,K.g,
      fun i z _ hi => K.hol i z hi,?_,?_⟩⟩,
    ⟨⟨K.q,K.right,fun _ => 0,fun _ z _ _ => (oxCoeff D X z).zero_mem,?_,?_⟩⟩⟩
  · intro i j z hz hi hj
    change a'.val (K.q i) (K.q j) z =
      a.val (K.p i) (K.p j) z + ((Comparison.integer hf K).val i j z : ℂ) +
        (K.g j z - K.g i z)
    rw [← Comparison.diff_integer hf K i j z hz hi hj]
    simp only [Comparison.diff,Pi.sub_apply]
    abel
  · intro i x d z hz hi hd
    rw [h i x d z hz hi,formsPlus_apply hf a (refinedForms hf R β) n (K.p i,i) x d z hz
      ⟨K.left _ hi,hi⟩]
    exact Comparison.change hf K e i x d z hz hi hd
  · intro i j z _ _ _
    simp only [Pi.zero_apply,sub_self,add_zero]
    rfl
  · intro i x d z hz hi hd
    have h₀ : d.deriv 0 z = 0 := by
      have k := deriv_sub d hd (K.hol i z hi) (K.hol i z hi)
      rwa [sub_self,sub_self] at k
    rw [h i x d z hz hi,h₀,mul_zero,add_zero]

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.TConnection
end
