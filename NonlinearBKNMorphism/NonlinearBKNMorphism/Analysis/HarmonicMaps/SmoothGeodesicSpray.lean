import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

open scoped ContDiff

noncomputable section

namespace ComplexFiberBundle.Analysis.HarmonicMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Geodesic spray calculation for the exponential map used in the
squared-distance argument underlying Theorem 5.16, source line 1986.
The curried bilinear map Γ x contracts the two coordinate vectors. -/
def sprayInChart (Γ : E → E →L[ℝ] E →L[ℝ] E) (p : E × E) : E × E :=
  (p.2, -(Γ p.1 p.2 p.2))

lemma contDiffAt_sprayInChart {Γ : E → E →L[ℝ] E →L[ℝ] E} {p : E × E}
    (hΓ : ContDiffAt ℝ ∞ Γ p.1) :
    ContDiffAt ℝ ∞ (sprayInChart Γ) p := by
  have h₁ : ContDiffAt ℝ ∞ (fun q : E × E => q.1) p := contDiff_fst.contDiffAt
  have h₂ : ContDiffAt ℝ ∞ (fun q : E × E => q.2) p := contDiff_snd.contDiffAt
  exact h₂.prodMk (((hΓ.comp p h₁).clm_apply h₂).clm_apply h₂).neg

/-- The induced tangent coordinate change of a base coordinate change. -/
def tangentChange (f : E → E) (p : E × E) : E × E :=
  (f p.1, fderiv ℝ f p.1 p.2)

/-- The differential of the tangent transition applied to the local spray.
The second derivative term comes from differentiating the moving frame. -/
theorem tangentChange_sprayInChart (Γ : E → E →L[ℝ] E →L[ℝ] E)
    {f : E → E} {p : E × E} (hf : DifferentiableAt ℝ f p.1)
    (hdf : DifferentiableAt ℝ (fderiv ℝ f) p.1) :
    fderiv ℝ (tangentChange f) p (sprayInChart Γ p) =
      (fderiv ℝ f p.1 p.2,
       fderiv ℝ (fderiv ℝ f) p.1 p.2 p.2 - fderiv ℝ f p.1 (Γ p.1 p.2 p.2)) := by
  have h₁ : HasFDerivAt (fun q : E × E => q.1) (ContinuousLinearMap.fst ℝ E E) p :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt
  have h₂ : HasFDerivAt (fun q : E × E => q.2) (ContinuousLinearMap.snd ℝ E E) p :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt
  have ht := (hf.hasFDerivAt.comp p h₁).prodMk
    ((hdf.hasFDerivAt.comp p h₁).clm_apply h₂)
  change fderiv ℝ (fun q : E × E => (f q.1, fderiv ℝ f q.1 q.2)) p
    (sprayInChart Γ p) = _
  simpa [sprayInChart, Function.comp_def, sub_eq_add_neg, add_comm] using
    congrArg (fun L : (E × E) →L[ℝ] (E × E) => L (sprayInChart Γ p)) ht.fderiv

end ComplexFiberBundle.Analysis.HarmonicMaps

end


open Filter
open scoped Topology

noncomputable section

namespace ComplexFiberBundle.Analysis.HarmonicMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coordinate Christoffel formula with the output index lowered by the
metric. This is the Koszul formula on constant coordinate vector fields. -/
def IsMetricChristoffelAt (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (x : E) : Prop :=
  ∀ u v w : E, g x (Γ x u v) w =
    (fderiv ℝ g x u v w + fderiv ℝ g x v u w - fderiv ℝ g x w u v) / 2

/-- Differentiate the metric pullback identity on a chart overlap, including
both derivatives of the moving coordinate vectors. -/
lemma metricDerivative_change
    {g h : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → E} {x : E}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h (f x))
    (hf : DifferentiableAt ℝ f x) (hdf : DifferentiableAt ℝ (fderiv ℝ f) x)
    (he : ∀ᶠ y in 𝓝 x, ∀ a b : E,
      g y a b = h (f y) (fderiv ℝ f y a) (fderiv ℝ f y b)) (d a b : E) :
    fderiv ℝ g x d a b =
      fderiv ℝ h (f x) (fderiv ℝ f x d) (fderiv ℝ f x a) (fderiv ℝ f x b) +
      h (f x) (fderiv ℝ (fderiv ℝ f) x d a) (fderiv ℝ f x b) +
      h (f x) (fderiv ℝ f x a) (fderiv ℝ (fderiv ℝ f) x d b) := by
  have ha : HasFDerivAt (fun _ : E => a) (0 : E →L[ℝ] E) x :=
    hasFDerivAt_const _ _
  have hb : HasFDerivAt (fun _ : E => b) (0 : E →L[ℝ] E) x :=
    hasFDerivAt_const _ _
  have hl := (hg.hasFDerivAt.clm_apply ha).clm_apply hb
  have hr := ((hh.hasFDerivAt.comp x hf.hasFDerivAt).clm_apply
    (hdf.hasFDerivAt.clm_apply ha)).clm_apply (hdf.hasFDerivAt.clm_apply hb)
  have he' : (fun y => g y a b) =ᶠ[𝓝 x]
      (fun y => h (f y) (fderiv ℝ f y a) (fderiv ℝ f y b)) :=
    he.mono fun _ hy => hy a b
  have eq := hl.unique (hr.congr_of_eventuallyEq he')
  simpa [Function.comp_def, add_assoc, add_comm, add_left_comm] using
    congrArg (fun L : E →L[ℝ] ℝ => L d) eq

/-- The coordinate sprays agree under tangent coordinate changes. The
second derivatives introduced by differentiating the metric cancel against
those of the tangent transition in the geodesic spray calculation for the
squared-distance argument underlying Theorem 5.16, source line 1986. -/
theorem tangentChange_spray_of_metric
    {g h : E → E →L[ℝ] E →L[ℝ] ℝ}
    {Γ Γ' : E → E →L[ℝ] E →L[ℝ] E} {f : E → E} {p : E × E}
    (hg : DifferentiableAt ℝ g p.1) (hh : DifferentiableAt ℝ h (f p.1))
    (hf : DifferentiableAt ℝ f p.1)
    (hdf : DifferentiableAt ℝ (fderiv ℝ f) p.1)
    (he : ∀ᶠ y in 𝓝 p.1, ∀ a b : E,
      g y a b = h (f y) (fderiv ℝ f y a) (fderiv ℝ f y b))
    (hsymm : ∀ a b : E, h (f p.1) a b = h (f p.1) b a)
    (hnd : Function.Injective (h (f p.1)))
    (hsurj : Function.Surjective (fderiv ℝ f p.1))
    (hsecond : ∀ a b : E, fderiv ℝ (fderiv ℝ f) p.1 a b =
      fderiv ℝ (fderiv ℝ f) p.1 b a)
    (hΓ : IsMetricChristoffelAt g Γ p.1)
    (hΓ' : IsMetricChristoffelAt h Γ' (f p.1)) :
    fderiv ℝ (tangentChange f) p (sprayInChart Γ p) =
      sprayInChart Γ' (tangentChange f p) := by
  rw [tangentChange_sprayInChart Γ hf hdf]
  refine Prod.ext rfl ?_
  change fderiv ℝ (fderiv ℝ f) p.1 p.2 p.2 -
      fderiv ℝ f p.1 (Γ p.1 p.2 p.2) =
    -(Γ' (f p.1) (fderiv ℝ f p.1 p.2) (fderiv ℝ f p.1 p.2))
  apply hnd
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := hsurj w
  rw [map_sub, map_neg, ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply]
  rw [← he.self_of_nhds (Γ p.1 p.2 p.2) v, hΓ p.2 p.2 v,
    hΓ' (fderiv ℝ f p.1 p.2) (fderiv ℝ f p.1 p.2) (fderiv ℝ f p.1 v)]
  rw [metricDerivative_change hg hh hf hdf he p.2 p.2 v,
    metricDerivative_change hg hh hf hdf he v p.2 p.2,
    hsecond v p.2,
    hsymm (fderiv ℝ (fderiv ℝ f) p.1 p.2 v) (fderiv ℝ f p.1 p.2)]
  ring

end ComplexFiberBundle.Analysis.HarmonicMaps

end


noncomputable section

namespace ComplexFiberBundle.Analysis.HarmonicMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Interchanging the two arguments is a continuous linear operation on
continuous bilinear maps. -/
private def interchangeArgs (A F : Type*) [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (A →L[ℝ] A →L[ℝ] F) →L[ℝ] A →L[ℝ] A →L[ℝ] F :=
  ((ContinuousLinearMap.compL ℝ A (A →L[ℝ] F) F).comp
    (ContinuousLinearMap.id ℝ (A →L[ℝ] F)).flip).flip

local instance bilinearFormTopology (A : Type*) [NormedAddCommGroup A]
    [NormedSpace ℝ A] : TopologicalSpace (A →L[ℝ] A →L[ℝ] ℝ) :=
  inferInstance

local instance bilinearFormNormedGroup (A : Type*) [NormedAddCommGroup A]
    [NormedSpace ℝ A] : NormedAddCommGroup (A →L[ℝ] A →L[ℝ] ℝ) :=
  inferInstance

local instance bilinearFormNormedSpace (A : Type*) [NormedAddCommGroup A]
    [NormedSpace ℝ A] : NormedSpace ℝ (A →L[ℝ] A →L[ℝ] ℝ) :=
  inferInstance

/-- The linear combination of the three permutations of the metric
 derivative in the coordinate Koszul formula. -/
def loweredChristoffelMap (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] :
    (A →L[ℝ] A →L[ℝ] A →L[ℝ] ℝ) →L[ℝ] A →L[ℝ] A →L[ℝ] A →L[ℝ] ℝ :=
  let σ := interchangeArgs A (A →L[ℝ] ℝ)
  let τ := ContinuousLinearMap.compL ℝ A (A →L[ℝ] A →L[ℝ] ℝ)
    (A →L[ℝ] A →L[ℝ] ℝ) (interchangeArgs A ℝ)
  (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ (A →L[ℝ] A →L[ℝ] A →L[ℝ] ℝ) +
    σ - τ.comp σ)

lemma loweredChristoffelMap_apply (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (u v w : E) :
    loweredChristoffelMap E D u v w = (D u v w + D v u w - D w u v) / 2 := by
  change (2 : ℝ)⁻¹ * (D u v w + D v u w - D w u v) = _
  ring

/-- Raise the output index of the coordinate Koszul formula using the
inverse metric. This is the Christoffel expression in the geodesic spray
calculation underlying Theorem 5.16, source line 1986. -/
def metricChristoffel (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) :
    E →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E (g x).inverse).comp
    (loweredChristoffelMap E (fderiv ℝ g x))

private lemma metric_apply_inverse {A : E →L[ℝ] E →L[ℝ] ℝ}
    (hA : A.IsInvertible) (b : E →L[ℝ] ℝ) : A (A.inverse b) = b := by
  rcases hA with ⟨e, rfl⟩
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply b

lemma isMetricChristoffelAt_metricChristoffel
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E} (hi : (g x).IsInvertible) :
    IsMetricChristoffelAt g (metricChristoffel g) x := by
  intro u v w
  change g x ((g x).inverse (loweredChristoffelMap E (fderiv ℝ g x) u v)) w = _
  rw [metric_apply_inverse hi, loweredChristoffelMap_apply]

/-- Smoothness of the Christoffel expression follows from smoothness of
inversion at the metric and the continuous linear permutations above. -/
theorem contDiffAt_metricChristoffel [CompleteSpace E]
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (hg : ContDiffAt ℝ ∞ g x) (hi : (g x).IsInvertible) :
    ContDiffAt ℝ ∞ (metricChristoffel g) x := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ g) x := hg.fderiv_right (m := ∞) (by simp)
  have hl : ContDiffAt ℝ ∞ (fun y => loweredChristoffelMap E (fderiv ℝ g y)) x :=
    (loweredChristoffelMap E).contDiff.contDiffAt.comp x hd
  have hinv : ContDiffAt ℝ ∞ (fun y => (g y).inverse) x :=
    hi.contDiffAt_map_inverse.comp x hg
  let K := ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E
  have hk := (ContinuousLinearMap.contDiff (n := ∞) K).contDiffAt.comp x hinv
  exact hk.clm_comp hl

end ComplexFiberBundle.Analysis.HarmonicMaps

end


noncomputable section

namespace ComplexFiberBundle.Analysis.HarmonicMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first component of the spray equation upgrades a coordinate curve
with C¹ velocity to a C² curve. Only a neighborhood of the time is needed. -/
lemma contDiffAt_two_of_velocity {x u : ℝ → E} {t : ℝ}
    (hu : ContDiffAt ℝ 1 u t)
    (hv : ∀ᶠ s in 𝓝 t, HasDerivAt x (u s) s) :
    ContDiffAt ℝ 2 x t := by
  have hL : ContDiffAt ℝ 1 (fun _ : ℝ => (1 : ℝ →L[ℝ] ℝ)) t :=
    contDiffAt_const
  apply (contDiffAt_succ_iff_hasFDerivAt (n := 1)).2
  refine ⟨fun s => (1 : ℝ →L[ℝ] ℝ).smulRight (u s), ?_, hL.smulRight hu⟩
  refine ⟨{s | HasDerivAt x (u s) s}, hv, ?_⟩
  intro s hs
  exact (show HasDerivAt x (u s) s from hs).hasFDerivAt

/-- Coordinate form of the integral-curve assertion in the geodesic spray
argument underlying Theorem 5.16, source line 1986. The open time set can be
restricted to the times spent in any one chart. The acceleration equation
is the vanishing of the covariant derivative of the velocity in that chart. -/
theorem spray_curve_iff (Γ : E → E →L[ℝ] E →L[ℝ] E)
    {J : Set ℝ} (hJ : IsOpen J) (x u : ℝ → E)
    (hu : ∀ t ∈ J, ContDiffAt ℝ 1 u t) :
    (∀ t ∈ J, HasDerivAt (fun s => (x s, u s)) (sprayInChart Γ (x t, u t)) t) ↔
    (∀ t ∈ J, ContDiffAt ℝ 2 x t ∧ u t = deriv x t ∧
      HasDerivAt (deriv x) (-(Γ (x t) (deriv x t) (deriv x t))) t) := by
  constructor
  · intro hz
    have hv : ∀ t ∈ J, HasDerivAt x (u t) t := by
      intro t ht
      exact (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t (hz t ht)
    intro t ht
    have hv' : ∀ᶠ s in 𝓝 t, HasDerivAt x (u s) s :=
      (hJ.eventually_mem ht).mono fun s hs => hv s hs
    have he : deriv x =ᶠ[𝓝 t] u := hv'.mono fun _ hs => hs.deriv
    refine ⟨contDiffAt_two_of_velocity (hu t ht) hv', (hv t ht).deriv.symm, ?_⟩
    have ha : HasDerivAt u (-(Γ (x t) (u t) (u t))) t :=
      (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t (hz t ht)
    rw [(hv t ht).deriv]
    exact ha.congr_of_eventuallyEq he
  · intro h t ht
    obtain ⟨hx, hv, ha⟩ := h t ht
    have he : u =ᶠ[𝓝 t] deriv x :=
      (hJ.eventually_mem ht).mono fun s hs => (h s hs).2.1
    have hd : HasDerivAt x (deriv x t) t :=
      (hx.differentiableAt (by decide)).hasDerivAt
    change HasDerivAt (fun s => (x s, u s)) (u t, -(Γ (x t) (u t) (u t))) t
    rw [hv]
    exact hd.prodMk (ha.congr_of_eventuallyEq he)

end ComplexFiberBundle.Analysis.HarmonicMaps

end

open scoped Manifold

noncomputable section

namespace ComplexFiberBundle.Analysis.HarmonicMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M]

/-- On an overlap, the derivative of the base coordinate change is the
linear transition used by the actual tangent bundle. -/
lemma chartChange_hasFDerivAt {a b r : M}
    (ha : r ∈ (chartAt E a).source) (hb : r ∈ (chartAt E b).source) :
    HasFDerivAt (chartAt E b ∘ (chartAt E a).symm)
      (tangentCoordChange 𝓘(ℝ, E) a b r) (chartAt E a r) := by
  have h : r ∈ (extChartAt 𝓘(ℝ, E) a).source ∩
      (extChartAt 𝓘(ℝ, E) b).source := by
    rw [extChartAt_source, extChartAt_source]
    exact ⟨ha, hb⟩
  have hd := hasFDerivWithinAt_tangentCoordChange h
  have hr : Set.range 𝓘(ℝ, E) = Set.univ :=
    Set.eq_univ_of_forall fun x => ⟨x, rfl⟩
  rw [hr, hasFDerivWithinAt_univ] at hd
  exact hd

/-- In induced tangent coordinates the actual bundle chart transition is
`(x,u) ↦ (f x, Df x u)`. This identifies the coordinate calculation for
the spray underlying Theorem 5.16 with the manifold tangent bundle. -/
lemma tangentBundle_change_apply (a b : TangentBundle 𝓘(ℝ, E) M)
    {y : E × E} (ha : y.1 ∈ (chartAt E a.1).target)
    (hb : (chartAt E a.1).symm y.1 ∈ (chartAt E b.1).source) :
    (extChartAt 𝓘(ℝ, E).tangent b ∘ (extChartAt 𝓘(ℝ, E).tangent a).symm) y =
      tangentChange (chartAt E b.1 ∘ (chartAt E a.1).symm) y := by
  let r := (chartAt E a.1).symm y.1
  have hra : r ∈ (chartAt E a.1).source := (chartAt E a.1).map_target ha
  have hd := chartChange_hasFDerivAt hra hb
  have he : chartAt E a.1 r = y.1 := (chartAt E a.1).right_inv ha
  rw [he] at hd
  have hm : r ∈ (extChartAt 𝓘(ℝ, E) a.1).source ∩
      (extChartAt 𝓘(ℝ, E) r).source ∩ (extChartAt 𝓘(ℝ, E) b.1).source := by
    simp only [extChartAt_source]
    exact ⟨⟨hra, mem_chart_source E r⟩, hb⟩
  change (chartAt E b.1 r, tangentCoordChange 𝓘(ℝ, E) r b.1 r
    (tangentCoordChange 𝓘(ℝ, E) a.1 r r y.2)) =
    (chartAt E b.1 r, fderiv ℝ (chartAt E b.1 ∘ (chartAt E a.1).symm) y.1 y.2)
  rw [tangentCoordChange_comp hm, hd.fderiv]

/-- The second tangent bundle transition is precisely the differential
appearing in `tangentChange_spray_of_metric`. -/
theorem tangentBundle_change_derivative (a b : TangentBundle 𝓘(ℝ, E) M)
    (hab : a.1 ∈ (chartAt E b.1).source) :
    tangentCoordChange 𝓘(ℝ, E).tangent a b a =
      fderiv ℝ (tangentChange (chartAt E b.1 ∘ (chartAt E a.1).symm))
        (extChartAt 𝓘(ℝ, E).tangent a a) := by
  have hr : Set.range 𝓘(ℝ, E).tangent = Set.univ :=
    Set.eq_univ_of_forall fun y => ⟨⟨y.1, y.2⟩, rfl⟩
  rw [tangentCoordChange_def, hr, fderivWithin_univ]
  apply Filter.EventuallyEq.fderiv_eq
  have ha := mem_chart_source E a.1
  have ht := (chartAt E a.1).map_source ha
  have hc : ContinuousAt (fun y : E × E => (chartAt E a.1).symm y.1)
      (extChartAt 𝓘(ℝ, E).tangent a a) :=
    by
      change ContinuousAt ((chartAt E a.1).symm ∘ (fun y : E × E => y.1))
        (extChartAt 𝓘(ℝ, E).tangent a a)
      apply ContinuousAt.comp
      · exact (chartAt E a.1).continuousAt_symm ht
      · exact continuousAt_fst
  have hb : (chartAt E b.1).source ∈
      𝓝 ((chartAt E a.1).symm (chartAt E a.1 a.1)) := by
    rw [(chartAt E a.1).left_inv ha]
    exact (chartAt E b.1).open_source.mem_nhds hab
  have hf : ContinuousAt (fun y : E × E => y.1)
      (extChartAt 𝓘(ℝ, E).tangent a a) := continuousAt_fst
  filter_upwards [hf.preimage_mem_nhds ((chartAt E a.1).open_target.mem_nhds ht),
    hc.preimage_mem_nhds hb] with y hya hyb
  exact tangentBundle_change_apply a b hya hyb

end ComplexFiberBundle.Analysis.HarmonicMaps

end


noncomputable section

namespace ComplexFiberBundle.Analysis.HarmonicMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The two changes of tangent coordinates on an overlap are inverse. -/
lemma chartTransition_leftInverse {a b r : M}
    (ha : r ∈ (chartAt E a).source) (hb : r ∈ (chartAt E b).source) :
    Function.LeftInverse (tangentCoordChange 𝓘(ℝ, E) b a r)
      (tangentCoordChange 𝓘(ℝ, E) a b r) := by
  have ha' : r ∈ (extChartAt 𝓘(ℝ, E) a).source := by
    rwa [extChartAt_source]
  have hb' : r ∈ (extChartAt 𝓘(ℝ, E) b).source := by
    rwa [extChartAt_source]
  intro u
  rw [tangentCoordChange_comp ⟨⟨ha', hb'⟩, ha'⟩, tangentCoordChange_self ha']

lemma contDiffAt_chartTransition {a b r : M}
    (ha : r ∈ (chartAt E a).source) (hb : r ∈ (chartAt E b).source) :
    ContDiffAt ℝ ∞ (chartAt E b ∘ (chartAt E a).symm) (chartAt E a r) := by
  have h : r ∈ (extChartAt 𝓘(ℝ, E) a).source ∩
      (extChartAt 𝓘(ℝ, E) b).source := by
    rw [extChartAt_source, extChartAt_source]
    exact ⟨ha, hb⟩
  have hs : extChartAt 𝓘(ℝ, E) a r ∈
      ((extChartAt 𝓘(ℝ, E) a).symm.trans (extChartAt 𝓘(ℝ, E) b)).source := by
    rw [PartialEquiv.trans_source'', PartialEquiv.symm_symm, PartialEquiv.symm_target]
    exact Set.mem_image_of_mem _ h
  have hc := contDiffWithinAt_ext_coord_change (n := ∞) b a hs
  have hr : Set.range 𝓘(ℝ, E) = Set.univ :=
    Set.eq_univ_of_forall fun x => ⟨x, rfl⟩
  rw [hr, contDiffWithinAt_univ] at hc
  exact hc

/-- The metric at `r` is stored in the preferred tangent coordinates at `r`.
Pull both arguments back to the chart centred at `a`. -/
def metricInChart (g : M → E →L[ℝ] E →L[ℝ] ℝ) (a : M) (x : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  let r := (chartAt E a).symm x
  let A := tangentCoordChange 𝓘(ℝ, E) a r r
  (((g r).comp A).flip.comp A).flip

lemma metricInChart_apply (g : M → E →L[ℝ] E →L[ℝ] ℝ) {a r : M}
    (ha : r ∈ (chartAt E a).source) (u v : E) :
    metricInChart g a (chartAt E a r) u v =
      g r (tangentCoordChange 𝓘(ℝ, E) a r r u)
        (tangentCoordChange 𝓘(ℝ, E) a r r v) := by
  simp only [metricInChart, (chartAt E a).left_inv ha,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply]

/-- Positive definiteness gives nondegeneracy in every chart, including
when the model space has dimension zero. -/
lemma metricInChart_injective (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ r : M, ∀ u : E, u ≠ 0 → 0 < g r u u)
    {a r : M} (ha : r ∈ (chartAt E a).source) :
    Function.Injective (metricInChart g a (chartAt E a r)) := by
  intro u v huv
  by_contra hne
  have hi := (chartTransition_leftInverse ha (mem_chart_source E r)).injective
  have hn : tangentCoordChange 𝓘(ℝ, E) a r r (u - v) ≠ 0 := by
    intro hz
    apply hne
    apply sub_eq_zero.mp
    apply hi
    rw [hz, map_zero]
  have hz : metricInChart g a (chartAt E a r) (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  have he : metricInChart g a (chartAt E a r) (u - v) (u - v) = 0 := by
    rw [hz]
    rfl
  rw [metricInChart_apply g ha] at he
  exact (ne_of_gt (hpos r _ hn)) he

/-- The metric pullback identity on a neighborhood of an overlap point.
This supplies the identity differentiated in the geodesic spray argument
for the squared-distance construction underlying Theorem 5.16, line 1986. -/
theorem metricInChart_change (g : M → E →L[ℝ] E →L[ℝ] ℝ) {a b r : M}
    (ha : r ∈ (chartAt E a).source) (hb : r ∈ (chartAt E b).source) :
    ∀ᶠ y in 𝓝 (chartAt E a r), ∀ u v : E,
      metricInChart g a y u v =
        metricInChart g b ((chartAt E b ∘ (chartAt E a).symm) y)
          (fderiv ℝ (chartAt E b ∘ (chartAt E a).symm) y u)
          (fderiv ℝ (chartAt E b ∘ (chartAt E a).symm) y v) := by
  have ht := (chartAt E a).map_source ha
  have hnb : (chartAt E b).source ∈
      𝓝 ((chartAt E a).symm (chartAt E a r)) := by
    rw [(chartAt E a).left_inv ha]
    exact (chartAt E b).open_source.mem_nhds hb
  filter_upwards [(chartAt E a).open_target.mem_nhds ht,
    ((chartAt E a).continuousAt_symm ht).preimage_mem_nhds hnb] with y hy hyb
  let s := (chartAt E a).symm y
  have hsa : s ∈ (chartAt E a).source := (chartAt E a).map_target hy
  have hsb : s ∈ (chartAt E b).source := hyb
  have hs : chartAt E a s = y := (chartAt E a).right_inv hy
  have hd := (chartChange_hasFDerivAt hsa hsb).fderiv
  rw [hs] at hd
  have hm : s ∈ (extChartAt 𝓘(ℝ, E) a).source ∩
      (extChartAt 𝓘(ℝ, E) b).source ∩ (extChartAt 𝓘(ℝ, E) s).source := by
    simp only [extChartAt_source]
    exact ⟨⟨hsa, hsb⟩, mem_chart_source E s⟩
  intro u v
  have he := metricInChart_apply g hsa u v
  rw [hs] at he
  change metricInChart g a y u v = metricInChart g b (chartAt E b s)
    (fderiv ℝ (chartAt E b ∘ (chartAt E a).symm) y u)
    (fderiv ℝ (chartAt E b ∘ (chartAt E a).symm) y v)
  rw [he, hd, metricInChart_apply g hsb, tangentCoordChange_comp hm,
    tangentCoordChange_comp hm]

end ComplexFiberBundle.Analysis.HarmonicMaps

end

noncomputable section

namespace ComplexFiberBundle.Analysis.HarmonicMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- In finite dimension an injective metric map onto the dual is an
isomorphism. The dimension argument also applies to the zero space. -/
lemma metricMap_isInvertible {A : E →L[ℝ] E →L[ℝ] ℝ}
    (hi : Function.Injective A) : A.IsInvertible := by
  let B : E →ₗ[ℝ] Module.Dual ℝ E :=
    { toFun := fun u => (A u).toLinearMap
      map_add' := by
        intro u v
        rw [map_add]
        rfl
      map_smul' := by
        intro c u
        rw [map_smul]
        rfl }
  have hB : Function.Injective B := by
    intro u v huv
    apply hi
    apply ContinuousLinearMap.ext
    intro w
    exact DFunLike.congr_fun huv w
  have hr : LinearMap.range B = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hB]
    exact (Module.finBasis ℝ E).toDualEquiv.finrank_eq
  have hs : Function.Surjective A := by
    intro w
    obtain ⟨u, hu⟩ := (LinearMap.range_eq_top.mp hr) w.toLinearMap
    refine ⟨u, ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    exact DFunLike.congr_fun hu v
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv, rfl⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M]

lemma metricInChart_isInvertible (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ r : M, ∀ u : E, u ≠ 0 → 0 < g r u u)
    {a r : M} (ha : r ∈ (chartAt E a).source) :
    (metricInChart g a (chartAt E a r)).IsInvertible :=
  metricMap_isInvertible (metricInChart_injective g hpos ha)

/-- Smoothness of the local geodesic spray for the exponential-map
argument underlying Theorem 5.16, source line 1986. Smoothness of the
metric is expressed in the induced coordinate frame. -/
theorem contDiffAt_metricSprayInChart (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ r : M, ∀ u : E, u ≠ 0 → 0 < g r u u)
    {a r : M} (ha : r ∈ (chartAt E a).source)
    (hg : ContDiffAt ℝ ∞ (metricInChart g a) (chartAt E a r)) (u : E) :
    ContDiffAt ℝ ∞ (sprayInChart (metricChristoffel (metricInChart g a)))
      (chartAt E a r, u) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact contDiffAt_sprayInChart
    (contDiffAt_metricChristoffel hg (metricInChart_isInvertible g hpos ha))

/-- The geodesic spray in the preferred tangent coordinates at each point
of the tangent bundle. Its values belong to the actual second tangent bundle. -/
def geodesicSpray (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (z : TangentBundle 𝓘(ℝ, E) M) : TangentSpace 𝓘(ℝ, E).tangent z :=
  sprayInChart (metricChristoffel (metricInChart g z.1))
    (extChartAt 𝓘(ℝ, E).tangent z z)

/-- Compatibility of the coordinate Levi-Civita sprays on an overlap.
The symmetry of the second derivative is supplied by smoothness of the
base chart transition. -/
lemma metricSpray_change (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ r : M, ∀ u v : E, g r u v = g r v u)
    (hpos : ∀ r : M, ∀ u : E, u ≠ 0 → 0 < g r u u)
    {a b r : M} (ha : r ∈ (chartAt E a).source)
    (hb : r ∈ (chartAt E b).source)
    (hga : ContDiffAt ℝ ∞ (metricInChart g a) (chartAt E a r))
    (hgb : ContDiffAt ℝ ∞ (metricInChart g b) (chartAt E b r)) (u : E) :
    fderiv ℝ (tangentChange (chartAt E b ∘ (chartAt E a).symm))
        (chartAt E a r, u)
        (sprayInChart (metricChristoffel (metricInChart g a)) (chartAt E a r, u)) =
      sprayInChart (metricChristoffel (metricInChart g b))
        (tangentChange (chartAt E b ∘ (chartAt E a).symm) (chartAt E a r, u)) := by
  let f := chartAt E b ∘ (chartAt E a).symm
  have he : f (chartAt E a r) = chartAt E b r :=
    congrArg (chartAt E b) ((chartAt E a).left_inv ha)
  have hf : ContDiffAt ℝ ∞ f (chartAt E a r) := contDiffAt_chartTransition ha hb
  have hdf : ContDiffAt ℝ ∞ (fderiv ℝ f) (chartAt E a r) :=
    hf.fderiv_right (m := ∞) (by simp)
  have hgb' : ContDiffAt ℝ ∞ (metricInChart g b) (f (chartAt E a r)) := by
    rw [he]
    exact hgb
  have hs : ∀ v w : E, metricInChart g b (f (chartAt E a r)) v w =
      metricInChart g b (f (chartAt E a r)) w v := by
    rw [he]
    intro v w
    rw [metricInChart_apply g hb, metricInChart_apply g hb]
    exact hsymm r _ _
  have hi : Function.Injective (metricInChart g b (f (chartAt E a r))) := by
    rw [he]
    exact metricInChart_injective g hpos hb
  have hsurj : Function.Surjective (fderiv ℝ f (chartAt E a r)) := by
    have hd : fderiv ℝ f (chartAt E a r) = tangentCoordChange 𝓘(ℝ, E) a b r :=
      (chartChange_hasFDerivAt ha hb).fderiv
    rw [hd]
    intro w
    exact ⟨tangentCoordChange 𝓘(ℝ, E) b a r w, chartTransition_leftInverse hb ha w⟩
  have hib : (metricInChart g b (f (chartAt E a r))).IsInvertible :=
    metricMap_isInvertible hi
  exact tangentChange_spray_of_metric
    (g := metricInChart g a) (h := metricInChart g b)
    (Γ := metricChristoffel (metricInChart g a))
    (Γ' := metricChristoffel (metricInChart g b))
    (f := f) (p := (chartAt E a r, u))
    (hga.differentiableAt (by simp)) (hgb'.differentiableAt (by simp))
    (hf.differentiableAt (by simp)) (hdf.differentiableAt (by simp))
    (metricInChart_change g ha hb) hs hi hsurj
    (hf.isSymmSndFDerivAt (by simp))
    (isMetricChristoffelAt_metricChristoffel (metricInChart_isInvertible g hpos ha))
    (isMetricChristoffelAt_metricChristoffel hib)

/-- In every induced tangent chart the global field has the prescribed
coordinate expression. This is the gluing step in the geodesic spray
construction for the exponential map underlying Theorem 5.16, line 1986. -/
theorem geodesicSpray_inChart (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ r : M, ∀ u v : E, g r u v = g r v u)
    (hpos : ∀ r : M, ∀ u : E, u ≠ 0 → 0 < g r u u)
    (hg : ∀ a r : M, r ∈ (chartAt E a).source →
      ContDiffAt ℝ ∞ (metricInChart g a) (chartAt E a r))
    (z b : TangentBundle 𝓘(ℝ, E) M) (hb : z.1 ∈ (chartAt E b.1).source) :
    tangentCoordChange 𝓘(ℝ, E).tangent z b z (geodesicSpray g z) =
      sprayInChart (metricChristoffel (metricInChart g b.1))
        (extChartAt 𝓘(ℝ, E).tangent b z) := by
  have ha := mem_chart_source E z.1
  have ht : (extChartAt 𝓘(ℝ, E).tangent z z).1 ∈
      (chartAt E z.1).target := (chartAt E z.1).map_source ha
  have hb' : (chartAt E z.1).symm (extChartAt 𝓘(ℝ, E).tangent z z).1 ∈
      (chartAt E b.1).source := by
    change (chartAt E z.1).symm (chartAt E z.1 z.1) ∈ (chartAt E b.1).source
    rw [(chartAt E z.1).left_inv ha]
    exact hb
  have hc := tangentBundle_change_apply z b
    (y := extChartAt 𝓘(ℝ, E).tangent z z) ht hb'
  rw [Function.comp_apply,
    (extChartAt 𝓘(ℝ, E).tangent z).left_inv (mem_extChartAt_source ..)] at hc
  unfold geodesicSpray
  rw [tangentBundle_change_derivative z b hb, hc]
  exact metricSpray_change g hsymm hpos ha hb (hg _ _ ha) (hg _ _ hb)
    (extChartAt 𝓘(ℝ, E).tangent z z).2

end ComplexFiberBundle.Analysis.HarmonicMaps

end


noncomputable section

namespace ComplexFiberBundle.Analysis.HarmonicMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The coordinate expressions glue to a smooth section of the second
 tangent bundle. This is the smooth vector field used in the exponential-map
 argument underlying Theorem 5.16, source line 1986. -/
theorem contMDiff_geodesicSpray (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ r : M, ∀ u v : E, g r u v = g r v u)
    (hpos : ∀ r : M, ∀ u : E, u ≠ 0 → 0 < g r u u)
    (hg : ∀ a r : M, r ∈ (chartAt E a).source →
      ContDiffAt ℝ ∞ (metricInChart g a) (chartAt E a r)) :
    ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent.tangent ∞
      (fun z : TangentBundle 𝓘(ℝ, E) M =>
        (⟨z, geodesicSpray g z⟩ : TangentBundle 𝓘(ℝ, E).tangent
          (TangentBundle 𝓘(ℝ, E) M))) := by
  intro b
  open Bundle FiberBundle VectorBundle in
    refine (contMDiffAt_section_iff (IB := 𝓘(ℝ, E).tangent)
      (F := E × E) (E := TangentSpace 𝓘(ℝ, E).tangent)
      (n := ∞) (s := geodesicSpray g) b).mpr ?_
  have hb := mem_chart_source E b.1
  have hs : ContDiffAt ℝ ∞
      (sprayInChart (metricChristoffel (metricInChart g b.1)))
      (extChartAt 𝓘(ℝ, E).tangent b b) :=
    contDiffAt_metricSprayInChart g hpos hb (hg _ _ hb)
      (extChartAt 𝓘(ℝ, E).tangent b b).2
  have hc : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E × E) ∞
      (extChartAt 𝓘(ℝ, E).tangent b) b := by
    apply contMDiffAt_extChartAt
  have hl : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E × E) ∞
      (sprayInChart (metricChristoffel (metricInChart g b.1)))
      (extChartAt 𝓘(ℝ, E).tangent b b) :=
    contMDiffAt_iff_contDiffAt.mpr hs
  apply (hl.comp b hc).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E).tangent) b] with z hz
  rw [extChartAt_source] at hz
  have hz' : z.1 ∈ (chartAt E b.1).source := by
    first | exact hz | exact hz.1 | exact hz.2.1
  exact geodesicSpray_inChart g hsymm hpos hg z b hz'

end ComplexFiberBundle.Analysis.HarmonicMaps

end


noncomputable section

namespace ComplexFiberBundle.Analysis.HarmonicMaps

/-- A prescribed manifold velocity is equivalent to the corresponding
ordinary velocity in every chart containing the point. The range condition
holds for both the boundaryless base model and its tangent model. -/
lemma hasMFDerivAt_iff_chart_velocity
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
    (hI : Set.range I = Set.univ) {c : ℝ → N} {t : ℝ}
    (hc : ContinuousAt c t) (v : TangentSpace I (c t)) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I c t ((1 : ℝ →L[ℝ] ℝ).smulRight v) ↔
      ∀ b : N, c t ∈ (extChartAt I b).source →
        HasDerivAt (extChartAt I b ∘ c)
          (tangentCoordChange I (c t) b (c t) v) t := by
  have ha := mem_extChartAt_source (I := I) (c t)
  constructor
  · intro h b hb
    have hd : HasDerivAt (extChartAt I (c t) ∘ c) (show F from v) t := by
      have hd' := h.2
      have hr : Set.range 𝓘(ℝ, ℝ) = Set.univ :=
        Set.eq_univ_of_forall fun x => ⟨x, rfl⟩
      rw [hr, hasFDerivWithinAt_univ] at hd'
      rw [hasDerivAt_iff_hasFDerivAt]
      exact hd'
    have hm : c t ∈ (extChartAt I (c t)).source ∩ (extChartAt I b).source :=
      ⟨ha, hb⟩
    have hf := hasFDerivWithinAt_tangentCoordChange hm
    rw [hI, hasFDerivWithinAt_univ] at hf
    have hcomp : HasDerivAt
        ((extChartAt I b ∘ (extChartAt I (c t)).symm) ∘ (extChartAt I (c t) ∘ c))
        (tangentCoordChange I (c t) b (c t) v) t := by
      apply HasFDerivAt.comp_hasDerivAt _ _ hd
      exact hf
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [hc.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) (c t))]
      with s hs
    simp only [Function.comp_apply, (extChartAt I (c t)).left_inv hs]
  · intro h
    have hd := h (c t) ha
    rw [tangentCoordChange_self (I := I) (x := c t) (z := c t) (v := v) ha] at hd
    have hd' : HasDerivAt (extChartAt I (c t) ∘ c) (show F from v) t := hd
    rw [hasDerivAt_iff_hasFDerivAt] at hd'
    refine ⟨hc, ?_⟩
    have hr : Set.range 𝓘(ℝ, ℝ) = Set.univ :=
      Set.eq_univ_of_forall fun x => ⟨x, rfl⟩
    rw [hr, hasFDerivWithinAt_univ]
    exact hd'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M]

/-- For the exponential-map argument underlying Theorem 5.16, line 1986,
the manifold integral-curve equation is precisely the prescribed pair of
coordinate equations in each induced tangent chart. -/
theorem isMIntegralCurveOn_geodesicSpray_iff_chart
    (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ r : M, ∀ u v : E, g r u v = g r v u)
    (hpos : ∀ r : M, ∀ u : E, u ≠ 0 → 0 < g r u u)
    (hg : ∀ a r : M, r ∈ (chartAt E a).source →
      ContDiffAt ℝ ∞ (metricInChart g a) (chartAt E a r))
    {J : Set ℝ} (hJ : IsOpen J) (z : ℝ → TangentBundle 𝓘(ℝ, E) M)
    (hz : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E).tangent 1 z J) :
    IsMIntegralCurveOn z (geodesicSpray g) J ↔
      ∀ t ∈ J, ∀ b : TangentBundle 𝓘(ℝ, E) M,
        z t ∈ (extChartAt 𝓘(ℝ, E).tangent b).source →
        HasDerivAt (extChartAt 𝓘(ℝ, E).tangent b ∘ z)
          (sprayInChart (metricChristoffel (metricInChart g b.1))
            (extChartAt 𝓘(ℝ, E).tangent b (z t))) t := by
  have hr : Set.range 𝓘(ℝ, E).tangent = Set.univ :=
    Set.eq_univ_of_forall fun y => ⟨⟨y.1, y.2⟩, rfl⟩
  have hc : ∀ t ∈ J, ContinuousAt z t := fun t ht =>
    hz.continuousOn.continuousAt (hJ.mem_nhds ht)
  have hbase : ∀ (t : ℝ) (b : TangentBundle 𝓘(ℝ, E) M),
      z t ∈ (extChartAt 𝓘(ℝ, E).tangent b).source →
      (z t).1 ∈ (chartAt E b.1).source := by
    intro t b hb
    rw [extChartAt_source] at hb
    first | exact hb | exact hb.1 | exact hb.2.1
  constructor
  · intro h t ht b hb
    have hd := (hasMFDerivAt_iff_chart_velocity hr (hc t ht)
      (geodesicSpray g (z t))).mp ((h t ht).hasMFDerivAt (hJ.mem_nhds ht)) b hb
    rw [geodesicSpray_inChart g hsymm hpos hg (z t) b (hbase t b hb)] at hd
    exact hd
  · intro h t ht
    apply HasMFDerivAt.hasMFDerivWithinAt
    apply (hasMFDerivAt_iff_chart_velocity hr (hc t ht)
      (geodesicSpray g (z t))).mpr
    intro b hb
    rw [geodesicSpray_inChart g hsymm hpos hg (z t) b (hbase t b hb)]
    exact h t ht b hb

end ComplexFiberBundle.Analysis.HarmonicMaps

end


noncomputable section

namespace ComplexFiberBundle.Analysis.HarmonicMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M]

/-- An affinely parametrized geodesic. In each coordinate frame the
covariant derivative of the velocity is x'' + Γ(x)(x',x'), with Γ given
by the metric Koszul formula above. -/
def IsMetricGeodesicOn (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (c : ℝ → M) (J : Set ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2 c J ∧
    ∀ t ∈ J, ∀ a : M, c t ∈ (chartAt E a).source →
      let x := chartAt E a ∘ c
      HasDerivAt (deriv x)
        (-(metricChristoffel (metricInChart g a) (x t) (deriv x t) (deriv x t))) t

/-- The velocity lift condition for a tangent-bundle curve, expressed
using the manifold derivative of its canonical base projection. -/
def IsVelocityLiftOn (z : ℝ → TangentBundle 𝓘(ℝ, E) M) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => (z s).1) t
    ((1 : ℝ →L[ℝ] ℝ).smulRight (z t).2)

private lemma inducedChart_source_iff (z b : TangentBundle 𝓘(ℝ, E) M) :
    z ∈ (extChartAt 𝓘(ℝ, E).tangent b).source ↔
      z.1 ∈ (chartAt E b.1).source := by
  rw [extChartAt_source]
  constructor
  · intro h
    first | exact h | exact h.1 | exact h.2.1
  · intro h
    first | exact h | exact ⟨h, h, Set.mem_univ _⟩ | exact ⟨h, h⟩

/-- The two first-order spray equations identify the curve with the
velocity lift of its C² projection and give zero covariant acceleration.
The time set may be any open set, including the empty set. -/
theorem isMIntegralCurveOn_geodesicSpray_iff_velocityLift
    (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ r : M, ∀ u v : E, g r u v = g r v u)
    (hpos : ∀ r : M, ∀ u : E, u ≠ 0 → 0 < g r u u)
    (hg : ∀ a r : M, r ∈ (chartAt E a).source →
      ContDiffAt ℝ ∞ (metricInChart g a) (chartAt E a r))
    {J : Set ℝ} (hJ : IsOpen J) (z : ℝ → TangentBundle 𝓘(ℝ, E) M)
    (hz : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E).tangent 1 z J) :
    IsMIntegralCurveOn z (geodesicSpray g) J ↔
      IsVelocityLiftOn z J ∧ IsMetricGeodesicOn g (fun s => (z s).1) J := by
  let c : ℝ → M := fun s => (z s).1
  let x : M → ℝ → E := fun a => chartAt E a ∘ c
  let u : M → ℝ → E := fun a s =>
    tangentCoordChange 𝓘(ℝ, E) (c s) a (c s) (z s).2
  let Γ := fun a : M => metricChristoffel (metricInChart g a)
  have hr : Set.range 𝓘(ℝ, E) = Set.univ :=
    Set.eq_univ_of_forall fun y => ⟨y, rfl⟩
  have hR : Set.range 𝓘(ℝ, ℝ) = Set.univ :=
    Set.eq_univ_of_forall fun y => ⟨y, rfl⟩
  have hc : ∀ t ∈ J, ContinuousAt c t := by
    intro t ht
    have hp : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) 1
        (fun p : TangentBundle 𝓘(ℝ, E) M => p.1) (z t) := by
      open Bundle FiberBundle VectorBundle in
        exact contMDiffAt_proj (IB := 𝓘(ℝ, E)) (F := E) (TangentSpace 𝓘(ℝ, E))
    exact (hp.comp t (hz.contMDiffAt (hJ.mem_nhds ht))).continuousAt
  have hlocal : ∀ t ∈ J, ∀ a : M, c t ∈ (chartAt E a).source →
      ∀ᶠ s in 𝓝 t, s ∈ J ∧ c s ∈ (chartAt E a).source := by
    intro t ht a ha
    exact (hJ.eventually_mem ht).and
      ((hc t ht).eventually ((chartAt E a).open_source.eventually_mem ha))
  rw [isMIntegralCurveOn_geodesicSpray_iff_chart g hsymm hpos hg hJ z hz]
  constructor
  · intro h
    have hp : ∀ t ∈ J, ∀ a : M, c t ∈ (chartAt E a).source →
        HasDerivAt (x a) (u a t) t ∧
        HasDerivAt (u a) (-(Γ a (x a t) (u a t) (u a t))) t := by
      intro t ht a ha
      let b : TangentBundle 𝓘(ℝ, E) M := ⟨a, 0⟩
      have hb : z t ∈ (extChartAt 𝓘(ℝ, E).tangent b).source :=
        (inducedChart_source_iff (z t) b).mpr ha
      have hd : HasDerivAt (fun s => (x a s, u a s))
          (sprayInChart (Γ a) (x a t, u a t)) t := h t ht b hb
      exact ⟨(ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t hd,
        (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t hd⟩
    have hv : ∀ t ∈ J, ∀ a : M, c t ∈ (chartAt E a).source →
        ∀ᶠ s in 𝓝 t, HasDerivAt (x a) (u a s) s := by
      intro t ht a ha
      exact (hlocal t ht a ha).mono fun s hs => (hp s hs.1 a hs.2).1
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      apply (hasMFDerivAt_iff_chart_velocity (I := 𝓘(ℝ, E)) hr
        (c := c) (hc t ht) (z t).2).mpr
      intro a ha
      rw [extChartAt_source] at ha
      exact (hp t ht a ha).1
    · intro t ht
      have hchart : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E × E) 1
          (extChartAt 𝓘(ℝ, E).tangent (z t)) (z t) := by
        apply contMDiffAt_extChartAt
      have hd : ContDiffAt ℝ 1 (extChartAt 𝓘(ℝ, E).tangent (z t) ∘ z) t :=
        contMDiffAt_iff_contDiffAt.mp
          (hchart.comp t (hz.contMDiffAt (hJ.mem_nhds ht)))
      have hu : ContDiffAt ℝ 1 (u (c t)) t := hd.snd
      have hx : ContDiffAt ℝ 2 (x (c t)) t :=
        contDiffAt_two_of_velocity hu (hv t ht (c t) (mem_chart_source E (c t)))
      have hm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2 c t := by
        rw [contMDiffAt_iff]
        refine ⟨hc t ht, ?_⟩
        rw [hR, contDiffWithinAt_univ]
        exact hx
      exact hm.contMDiffWithinAt
    · intro t ht a ha
      have he : deriv (x a) =ᶠ[𝓝 t] u a :=
        (hv t ht a ha).mono fun _ hs => hs.deriv
      change HasDerivAt (deriv (x a))
        (-(Γ a (x a t) (deriv (x a) t) (deriv (x a) t))) t
      rw [he.eq_of_nhds]
      exact (hp t ht a ha).2.congr_of_eventuallyEq he
  · rintro ⟨hlift, _, hacc⟩
    have hv : ∀ t ∈ J, ∀ a : M, c t ∈ (chartAt E a).source →
        HasDerivAt (x a) (u a t) t := by
      intro t ht a ha
      have ha' : c t ∈ (extChartAt 𝓘(ℝ, E) a).source := by
        rwa [extChartAt_source]
      exact (hasMFDerivAt_iff_chart_velocity (I := 𝓘(ℝ, E)) hr
        (c := c) (hc t ht) (z t).2).mp (hlift t ht) a ha'
    intro t ht b hb
    have ha : c t ∈ (chartAt E b.1).source :=
      (inducedChart_source_iff (z t) b).mp hb
    have hd := hv t ht b.1 ha
    have he : u b.1 =ᶠ[𝓝 t] deriv (x b.1) :=
      (hlocal t ht b.1 ha).mono fun s hs => (hv s hs.1 b.1 hs.2).deriv.symm
    have ha' : HasDerivAt (deriv (x b.1))
        (-(Γ b.1 (x b.1 t) (deriv (x b.1) t) (deriv (x b.1) t))) t :=
      hacc t ht b.1 ha
    rw [hd.deriv] at ha'
    change HasDerivAt (fun s => (x b.1 s, u b.1 s))
      (u b.1 t, -(Γ b.1 (x b.1 t) (u b.1 t) (u b.1 t))) t
    exact hd.prodMk (ha'.congr_of_eventuallyEq he)

/-- Geodesic spray for the exponential-map construction in the
squared-distance argument underlying Theorem 5.16 of Li–Sheng, line 1986.
The metric is represented in the preferred tangent frame at each point.
The conclusions give the Levi-Civita Christoffel formula, the smooth
global section, its expression in every induced chart, and the precise
characterization of its integral curves as velocity lifts of geodesics. -/
theorem smoothGeodesicSpray
    (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ r : M, ∀ u v : E, g r u v = g r v u)
    (hpos : ∀ r : M, ∀ u : E, u ≠ 0 → 0 < g r u u)
    (hg : ∀ a r : M, r ∈ (chartAt E a).source →
      ContDiffAt ℝ ∞ (metricInChart g a) (chartAt E a r)) :
    (∀ a r : M, r ∈ (chartAt E a).source →
      IsMetricChristoffelAt (metricInChart g a)
        (metricChristoffel (metricInChart g a)) (chartAt E a r)) ∧
    ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent.tangent ∞
      (fun z : TangentBundle 𝓘(ℝ, E) M =>
        (⟨z, geodesicSpray g z⟩ : TangentBundle 𝓘(ℝ, E).tangent
          (TangentBundle 𝓘(ℝ, E) M))) ∧
    (∀ z b : TangentBundle 𝓘(ℝ, E) M, z.1 ∈ (chartAt E b.1).source →
      tangentCoordChange 𝓘(ℝ, E).tangent z b z (geodesicSpray g z) =
        sprayInChart (metricChristoffel (metricInChart g b.1))
          (extChartAt 𝓘(ℝ, E).tangent b z)) ∧
    (∀ J : Set ℝ, IsOpen J → ∀ z : ℝ → TangentBundle 𝓘(ℝ, E) M,
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E).tangent 1 z J →
      (IsMIntegralCurveOn z (geodesicSpray g) J ↔
        IsVelocityLiftOn z J ∧ IsMetricGeodesicOn g (fun s => (z s).1) J)) := by
  refine ⟨?_, contMDiff_geodesicSpray g hsymm hpos hg,
    geodesicSpray_inChart g hsymm hpos hg, ?_⟩
  · intro a r ha
    exact isMetricChristoffelAt_metricChristoffel
      (metricInChart_isInvertible g hpos ha)
  · intro J hJ z hz
    exact isMIntegralCurveOn_geodesicSpray_iff_velocityLift g hsymm hpos hg hJ z hz

end ComplexFiberBundle.Analysis.HarmonicMaps

end
