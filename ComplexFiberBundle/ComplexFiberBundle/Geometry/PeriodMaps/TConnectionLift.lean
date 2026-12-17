import ComplexFiberBundle.Geometry.PeriodMaps.DegreeZeroLogLift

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

variable {t : S → ℂ} {U : Opens S} {L : Line hf V}

/-- Forms in the local frames of a multiplicative line cocycle.
No logarithms of the transition functions are part of the input. -/
abbrev UnitForms (L : Line hf V) :=
  (i : L.I) → Omega D E f (preOpen hf.continuous V ⊓ L.patch i)

def lineOp (t : S → ℂ) (L : Line hf V) (β : UnitForms hf L)
    (i : L.I) {x : X} (d : Projection D E f x) (g : X → ℂ) (z : X) :=
  t (f z) * d.deriv g z + tau * (β i).coeff x d z * g z

/-- The operators on line frames intertwine on pairwise overlaps
when sections are identified by the given holomorphic units. -/
def LineConnection (t : S → ℂ) (L : Line hf V) (β : UnitForms hf L) : Prop :=
  ∀ i j x (d : Projection D E f x) z, z ∈ preOpen hf.continuous V →
    z ∈ L.patch i → z ∈ L.patch j → z ∈ d.c.source →
    ∀ v, v ∈ oxCoeff D X z →
      lineOp hf t L β i d ((uval ∘ L.val i j) * v) z =
      uval (L.val i j z) * lineOp hf t L β j d v z

theorem exp_operator_iff (a : Logarithms hf V) (α : LocalForms hf a) :
    LineConnection hf t (expTransitions D a) α ↔ Compatible hf t a α :=
  (operator_iff hf).symm

variable {ι : U ≤ V} {a : Logarithms hf U}

theorem RefinedLog.class_eq (R : RefinedLog hf ι L a) :
    Cech.cl (Cech.shrink (pre_le hf.continuous ι) L) =
      Cech.cl (expTransitions D a) := by
  apply Quot.sound
  refine ⟨R.r,fun _ => 0,R.sub,fun _ z _ _ => (unitCoeff D X z).zero_mem,?_⟩
  intro i j z hz hi hj
  simp only [Pi.zero_apply,sub_self,add_zero]
  exact R.transition i j z hz hi hj

def refinedForms (R : RefinedLog hf ι L a) (β : UnitForms hf L) : LocalForms hf a :=
  fun i => Omega.res (inf_le_inf (pre_le hf.continuous ι) (R.sub i)) (β (R.r i))

theorem refinedOp (R : RefinedLog hf ι L a) (β : UnitForms hf L) (i : a.I)
    {x z : X} (d : Projection D E f x) (hz : z ∈ preOpen hf.continuous U)
    (hi : z ∈ a.patch i) {v : X → ℂ} :
    op hf t a (refinedForms hf R β) i d v z = lineOp hf t L β (R.r i) d v z := by
  classical
  have hm : z ∈ preOpen hf.continuous U ⊓ a.patch i := ⟨hz,hi⟩
  simp only [op,lineOp,refinedForms,Omega.res,ite_eq_left hm]

theorem deriv_equal {x z : X} (d : Projection D E f x) (hd : z ∈ d.c.source)
    {u v : X → ℂ} (e : u =ᶠ[𝓝 z] v) : d.deriv u z = d.deriv v z := by
  change fderiv ℂ (u ∘ d.c.symm) (d.c z) (0,1) = fderiv ℂ (v ∘ d.c.symm) (d.c z) (0,1)
  rw [(e.comp_tendsto (d.inv_at hd)).fderiv_eq]

theorem refined_compatible (R : RefinedLog hf ι L a) {β : UnitForms hf L}
    (e : LineConnection hf t L β) :
    Compatible hf t a (refinedForms hf R β) := by
  apply (operator_iff hf).mpr
  intro i j x d z hz hi hj hd v hv
  have he : (uval ∘ (expTransitions D a).val i j) * v =ᶠ[𝓝 z]
      (uval ∘ L.val (R.r i) (R.r j)) * v := by
    filter_upwards [(preOpen hf.continuous U).isOpen.eventually_mem hz,
      (a.patch i).isOpen.eventually_mem hi,(a.patch j).isOpen.eventually_mem hj] with y hy yi yj
    exact congrArg (fun w => uval w * v y) (R.transition i j y hy yi yj)
  have eq : (expTransitions D a).val i j z = L.val (R.r i) (R.r j) z := R.transition i j z hz hi hj
  rw [refinedOp hf R β i d hz hi,refinedOp hf R β j d hz hj,eq,
    ← e (R.r i) (R.r j) x d z (pre_le hf.continuous ι hz) (R.sub _ hi) (R.sub _ hj) hd v hv]
  unfold lineOp
  rw [he.eq_of_nhds,deriv_equal d hd he]

variable (family : SmoothProjectiveCurves f) [RegularSpace X]

include family in
/-- A genuine degree-zero t-connection has a local additive
presentation on a refinement of its own frames. -/
theorem local_logarithms (L : Line hf V) (h : DegreeZero hf L) (β : UnitForms hf L)
    (e : LineConnection hf t L β) (s : V) :
    ∃ U : Opens S, s.val ∈ U ∧ ∃ (i : U ≤ V) (a : Logarithms hf U) (R : RefinedLog hf i L a),
      Compatible hf t a (refinedForms hf R β) := by
  obtain ⟨U,hu,i,a,⟨R⟩⟩ := refined_log hf family L h s
  exact ⟨U,hu,i,a,R,refined_compatible hf R e⟩

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.TConnection
end
