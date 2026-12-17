import ComplexFiberBundle.Geometry.PeriodMaps.TConnectionPeriods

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

/-- The equation of a relative flat class and an additive logarithm, in
the unrestricted-function resolution computing analytic cohomology. -/
def Incidence (ht : Parameter E V t) (c : BasicCocycle hf V) (a : Logarithms hf V) : Prop :=
  let u := GeometricLeray.encode (oxCompare D) a (freeLift a) (freeLift_diff a)
  (analyticToOx E D hf).mapHOne _
    (GeometricLeray.comparison (invCoeff_germs f (analyticCoordinates E)) (Cech.cl c)) =
    clQ (oxGerm.mixCode hf t (fun _ => 0) ht (parameter_const E V 0) u u)

/-- Refine the line frames and the given flat cocycle simultaneously. -/
def refineFlat (c : BasicCocycle hf V) (a : Logarithms hf V) : BasicCocycle hf V where
  I := a.I × c.I
  patch i := a.patch i.1 ⊓ c.patch i.2
  cover z hz := by
    obtain ⟨i,hi⟩ := a.cover z hz
    obtain ⟨j,hj⟩ := c.cover z hz
    exact ⟨(i,j),hi,hj⟩
  val i j := c.val i.2 j.2
  reg i j z hz hi hj := c.reg _ _ z hz hi.2 hj.2
  cycle i j l z hz hi hj hl := c.cycle _ _ _ z hz hi.2 hj.2 hl.2

theorem refineFlat_class (c : BasicCocycle hf V) (a : Logarithms hf V) :
    Cech.cl c = Cech.cl (refineFlat hf c a) := by
  apply Quot.sound
  refine ⟨Prod.snd,fun _ => 0,fun _ => inf_le_right,
    fun _ z _ _ => (basic E f z).zero_mem,?_⟩
  intro i j z _ _ _
  simp only [Pi.zero_apply,sub_self,add_zero]
  rfl

theorem analytic_lifts (ht : Parameter E V t) (e : Incidence hf ht c a) :
    ∃ b : X → ℂ, ∀ i z, z ∈ preOpen hf.continuous V → z ∈ a.patch i →
      (t ∘ f) * freeLift a i - selected c (freeLift c) z - b ∈ oxCoeff D X z := by
  let u := GeometricLeray.encode (oxCompare D) a (freeLift a) (freeLift_diff a)
  let v := GeometricLeray.encode (invCoeff_germs f (analyticCoordinates E)) c
    (freeLift c) (freeLift_diff c)
  obtain ⟨b,hb⟩ := (eq_classes ((analyticToOx E D hf).mapCode v)
      (oxGerm.mixCode hf t (fun _ => 0) ht (parameter_const E V 0) u u)).mp e
  refine ⟨b,?_⟩
  intro i z hz hi
  have h := hb z hz
  change mixFn f t (fun _ => (0:ℂ)) (selected a (freeLift a) z) (selected a (freeLift a) z) -
    selected c (freeLift c) z - b ∈ oxCoeff D X z at h
  have q := primitive_on_patch (oxCompare D) a (freeLift a) (freeLift_diff a) i z hz hi
  convert (oxCoeff D X z).sub_mem h (mul_mem (param_mem hf ht hz) q) using 1
  funext y
  simp only [mixFn,Pi.sub_apply,Pi.mul_apply,Function.comp_apply]
  ring

variable [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

/-- Recover all the one-forms on the original logarithmic frames.
There is no division by the parameter, including in the construction
of the primitive code. -/
theorem realize (ht : Parameter E V t) (e : Incidence hf ht c a) :
    ∃ α : LocalForms hf a, Compatible hf t a α ∧
      Nonempty (Resolves hf t a α (refineFlat hf c a)) := by
  classical
  obtain ⟨b,hb⟩ := analytic_lifts hf ht e
  let U := preOpen hf.continuous V
  let v := GeometricLeray.encode (invCoeff_germs f (analyticCoordinates E)) c
    (freeLift c) (freeLift_diff c)
  let p (i : a.I) : Primitives D E f (U ⊓ a.patch i) :=
    { code :=
        { rep := fun z => (t ∘ f) * freeLift a i - v.rep z - b
          lift := by
            intro z hz
            obtain ⟨g,hg⟩ := v.lift z hz.1
            refine ⟨(t ∘ f) * freeLift a i - g - b,?_⟩
            filter_upwards [hg] with y hy
            convert (basic E f y).neg_mem hy using 1
            abel }
      reg := fun z hz => hb i z hz.1 hz.2 }
  let α : LocalForms hf a := fun i => differential hf (p i)
  let h (i : a.I × c.I) := (t ∘ f) * freeLift a i.1 - freeLift c i.2 - b
  have dh (i : a.I × c.I) (z : X) (hz : z ∈ U) (hi : z ∈ (refineFlat hf c a).patch i) :
      h i - (p i.1).code.rep z ∈ basic E f z := by
    have q := primitive_on_patch (invCoeff_germs f (analyticCoordinates E))
      c (freeLift c) (freeLift_diff c) i.2 z hz hi.2
    change _ - ((t ∘ f) * freeLift a i.1 - selected c (freeLift c) z - b) ∈ _
    unfold h
    convert q using 1
    abel
  have hol (i : a.I × c.I) (z : X) (hz : z ∈ U) (hi : z ∈ (refineFlat hf c a).patch i) :
      h i ∈ oxCoeff D X z := by
    have k : h i - (p i.1).code.rep z ∈ oxCoeff D X z := analyticToOx E D hf z _ (dh i z hz hi)
    simpa only [sub_add_cancel] using (oxCoeff D X z).add_mem k ((p i.1).reg z ⟨hz,hi.1⟩)
  have form (i : a.I × c.I) (x : X) (d : Projection D E f x) (z : X)
      (hz : z ∈ U) (hi : z ∈ (refineFlat hf c a).patch i) (hd : z ∈ d.c.source) :
      d.deriv (h i) z = (α i.1).coeff x d z := by
    have m := (p i.1).reg z ⟨hz,hi.1⟩
    change _ = differentiated (p i.1) x d z
    rw [differentiated_apply (p i.1) d (z := z) ⟨hz,hi.1⟩ hd]
    exact ((same_deriv d hd (hol i z hz hi) m).mp (dh i z hz hi)).eq_of_nhds
  refine ⟨α,?_,⟨⟨Prod.fst,fun _ => inf_le_left,h,hol,form,?_⟩⟩⟩
  · intro i j x d z hz hi hj hd
    obtain ⟨k,hk⟩ := c.cover z hz
    have ha := a.reg i j z hz hi hj
    have h' : h (j,k) - h (i,k) =ᶠ[𝓝 z] (t ∘ f) * a.val i j := by
      filter_upwards [U.isOpen.eventually_mem hz,
        (a.patch i).isOpen.eventually_mem hi,(a.patch j).isOpen.eventually_mem hj] with y hy yi yj
      simp only [h,Pi.sub_apply,Pi.mul_apply,← freeLift_diff a i j y hy yi yj]
      ring
    have m := (same_deriv d hd ((oxCoeff D X z).sub_mem (hol (j,k) z hz ⟨hj,hk⟩)
      (hol (i,k) z hz ⟨hi,hk⟩)) (mul_mem (param_mem hf ht hz) ha)).mp
    have he : h (j,k) - h (i,k) - (t ∘ f) * a.val i j ∈ basic E f z := by
      refine ⟨0,(parameter_const E V 0) _ hz,?_⟩
      filter_upwards [h'] with y hy
      exact sub_eq_zero.mpr hy
    have k' := (m he).eq_of_nhds
    rw [deriv_sub d hd (hol (j,k) z hz ⟨hj,hk⟩) (hol (i,k) z hz ⟨hi,hk⟩),
      form (j,k) x d z hz ⟨hj,hk⟩ hd,form (i,k) x d z hz ⟨hi,hk⟩ hd,
      deriv_param_mul hf ht d hd hz ha] at k'
    exact k'
  · intro i j z hz hi hj
    change c.val i.2 j.2 z = t (f z) * a.val i.1 j.1 z - (h j z - h i z)
    rw [← freeLift_diff a _ _ z hz hi.1 hj.1,← freeLift_diff c _ _ z hz hi.2 hj.2]
    simp only [h,Pi.sub_apply,Pi.mul_apply,Function.comp_apply]
    ring

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.TConnection
end
