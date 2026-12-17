import ComplexFiberBundle.Geometry.PeriodMaps.RelativeTConnection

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

/-- Gauge transformations act through honest line bundle isomorphisms. -/
theorem gauge_logarithms (G : Gauge hf t a α a' α') : Cech.cl a = Cech.cl a' :=
  Quot.sound ⟨G.r,G.b,G.sub,G.hol,G.jump⟩

/-- The differential identity is preserved by a change of frame. -/
theorem gauge_compatible (G : Gauge hf t a α a' α') (e : Compatible hf t a α) :
    Compatible hf t a' α' := by
  intro i j x d z hz hi hj hd
  have he : a'.val i j =ᶠ[𝓝 z] a.val (G.r i) (G.r j) + (G.b j - G.b i) := by
    filter_upwards [(preOpen hf.continuous V).isOpen.eventually_mem hz,
      (a'.patch i).isOpen.eventually_mem hi,(a'.patch j).isOpen.eventually_mem hj] with y hy yi yj
    exact G.jump i j y hy yi yj
  have hder : d.deriv (a'.val i j) z =
      d.deriv (a.val (G.r i) (G.r j) + (G.b j - G.b i)) z := by
    change fderiv ℂ (a'.val i j ∘ d.c.symm) (d.c z) (0,1) =
      fderiv ℂ ((a.val (G.r i) (G.r j) + (G.b j - G.b i)) ∘ d.c.symm) (d.c z) (0,1)
    rw [(he.comp_tendsto (d.inv_at hd)).fderiv_eq]
  have p := G.hol i z hz hi
  have q := G.hol j z hz hj
  have m := a.reg _ _ z hz (G.sub i hi) (G.sub j hj)
  rw [G.form j x d z hz hj hd,G.form i x d z hz hi hd,hder,
    deriv_add d hd m ((oxCoeff D X z).sub_mem q p),deriv_sub d hd q p]
  linear_combination e (G.r i) (G.r j) x d z hz (G.sub i hi) (G.sub j hj) hd

variable [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

/-- Pulling primitives back along a gauge replaces h' by h'−t b.
The same relative flat cocycle works before the gauge transformation. -/
def gauge_primitives (ht : Parameter E V t) (G : Gauge hf t a α a' α')
    (P : Resolves hf t a' α' c') : Resolves hf t a α c' where
  r i := G.r (P.r i)
  sub i := (P.sub i).trans (G.sub _)
  h i := P.h i - (t ∘ f) * G.b (P.r i)
  hol i z hz hi := (oxCoeff D X z).sub_mem (P.hol i z hz hi)
    (mul_mem (param_mem hf ht hz) (G.hol _ z hz (P.sub i hi)))
  dh i x d z hz hi hd := by
    have p := G.hol _ z hz (P.sub i hi)
    rw [deriv_sub d hd (P.hol i z hz hi) (mul_mem (param_mem hf ht hz) p),
      deriv_param_mul hf ht d hd hz p,P.dh i x d z hz hi hd,G.form _ x d z hz (P.sub i hi) hd,
      add_sub_cancel_right]
  val i j z hz hi hj := by
    rw [P.val i j z hz hi hj,G.jump _ _ z hz (P.sub i hi) (P.sub j hj)]
    simp only [Pi.sub_apply,Pi.mul_apply,Function.comp_apply]
    ring

include surj dim in
/-- On a common refinement, two local integrations differ by a
coboundary of functions from the base. -/
theorem resolve_unique (ht : Parameter E V t) (e : Compatible hf t a α)
    (P : Resolves hf t a α c) (Q : Resolves hf t a α c') :
    Cech.cl c = Cech.cl c' := by
  let U := preOpen hf.continuous V
  let W (i : c.I × c'.I) := c.patch i.1 ⊓ c'.patch i.2
  let B (i : c.I × c'.I) :=
    (t ∘ f) * a.val (P.r i.1) (Q.r i.2) - (Q.h i.2 - P.h i.1)
  have regB (i : c.I × c'.I) (z : X) (hz : z ∈ U) (hi : z ∈ W i) :
      B i ∈ basic E f z := by
    have ha := a.reg _ _ z hz (P.sub _ hi.1) (Q.sub _ hi.2)
    apply basic_of_zero hf surj dim (u := B i) ((oxCoeff D X z).sub_mem
      (mul_mem (param_mem hf ht hz) ha)
      ((oxCoeff D X z).sub_mem (Q.hol _ z hz hi.2) (P.hol _ z hz hi.1)))
    filter_upwards [U.isOpen.eventually_mem hz,(W i).isOpen.eventually_mem hi] with y hy yi x d hd
    have m := a.reg _ _ y hy (P.sub _ yi.1) (Q.sub _ yi.2)
    have p := P.hol _ y hy yi.1
    have q := Q.hol _ y hy yi.2
    unfold B
    rw [deriv_sub d hd (mul_mem (param_mem hf ht hy) m) ((oxCoeff D X y).sub_mem q p),
      deriv_param_mul hf ht d hd hy m,deriv_sub d hd q p,
      Q.dh _ x d y hy yi.2 hd,P.dh _ x d y hy yi.1 hd,
      e _ _ x d y hy (P.sub _ yi.1) (Q.sub _ yi.2) hd,sub_self]
  let k : BasicCocycle hf V :=
    { I := c.I × c'.I
      patch := W
      cover := by
        intro z hz
        obtain ⟨i,hi⟩ := c.cover z hz
        obtain ⟨j,hj⟩ := c'.cover z hz
        exact ⟨(i,j),hi,hj⟩
      val i j := c'.val i.2 j.2
      reg i j z hz hi hj := c'.reg _ _ z hz hi.2 hj.2
      cycle i j l z hz hi hj hl := c'.cycle _ _ _ z hz hi.2 hj.2 hl.2 }
  have he : Cech.cl c' = Cech.cl k := by
    apply Quot.sound
    refine ⟨Prod.snd,fun _ => 0,fun _ => inf_le_right,
      fun _ z _ _ => (basic E f z).zero_mem,?_⟩
    intro i j z _ _ _
    simp only [Pi.zero_apply,sub_self,add_zero]
    rfl
  refine Eq.trans ?_ he.symm
  apply Quot.sound
  refine ⟨Prod.fst,B,fun _ => inf_le_left,regB,?_⟩
  intro i j z hz hi hj
  change c'.val i.2 j.2 z = c.val i.1 j.1 z + (B j z - B i z)
  have h₁ := a.cycle _ _ _ z hz (P.sub _ hi.1) (Q.sub _ hi.2) (Q.sub _ hj.2)
  have h₂ := a.cycle _ _ _ z hz (P.sub _ hi.1) (P.sub _ hj.1) (Q.sub _ hj.2)
  rw [P.val _ _ z hz hi.1 hj.1,Q.val _ _ z hz hi.2 hj.2]
  simp only [B,Pi.sub_apply,Pi.mul_apply,Function.comp_apply]
  linear_combination (t (f z)) * h₁ - (t (f z)) * h₂

include surj dim in
theorem gauge_invariant (ht : Parameter E V t) (e : Compatible hf t a α)
    (G : Gauge hf t a α a' α') (P : Resolves hf t a α c) (Q : Resolves hf t a' α' c') :
    Cech.cl c = Cech.cl c' :=
  resolve_unique hf surj dim ht e P (gauge_primitives hf ht G Q)

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.TConnection
end
