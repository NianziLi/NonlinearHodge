import ComplexFiberBundle.Geometry.Mabuchi.ProperKahlerPullback
import ComplexFiberBundle.Geometry.Mabuchi.KahlerCompactClosedTest
import ComplexFiberBundle.Geometry.Mabuchi.JointSmoothMetricPullback
import Mathlib.Topology.Algebra.Group.Basic

/-! Lemma 5.26, preservation of the de Rham representative space.
The tensor calculus below specializes the chart proof of
ConnectedActionPreservesKahlerClass to a single biholomorphism. Its
private coordinate lemmas are included locally to avoid imposing a
finite-dimensional holomorphic action on the diffeomorphism group.
Homotopy invariance uses the global primitive on the cylinder. -/
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass
open NzLean.NonlinearHarmonicMetrics.ClosedAutomorphismSubgroupInDiff

namespace ComplexFiberBundle.Geometry.Mabuchi
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

namespace DeRhamPull
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y]
private def ChartSmooth (f : Y → Y) : Prop :=
  Continuous f ∧ ∀ (a b : Y) (x : E),
    x ∈ (chartAt E a).target →
    f ((chartAt E a).symm x) ∈ (chartAt E b).source →
    ContDiffAt ℝ ∞ (coordinates E f a b) x

variable {E}
private lemma addOne {α β : Y → E →L[ℝ] ℝ}
    (ha : SmoothOne α) (hb : SmoothOne β) :
    SmoothOne (α + β) ∧ exteriorOne (α + β) = exteriorOne α + exteriorOne β := by
  have hchart (a : Y) : oneChart (α + β) a =
      fun z => oneChart α a z + oneChart β a z := by
    funext z
    apply ContinuousLinearMap.ext
    intro v
    rfl
  constructor
  · intro a z hz
    rw [hchart]
    exact (ha a z hz).add (hb a z hz)
  · funext y
    let p := chartAt E y y
    have hp : p ∈ (chartAt E y).target :=
      (chartAt E y).map_source (mem_chart_source E y)
    let D := fderiv ℝ (oneChart α y) p
    let L := fderiv ℝ (oneChart β y) p
    have hd : fderiv ℝ (oneChart (α + β) y) p = D + L := by
      rw [hchart]
      exact (((ha y p hp).differentiableAt (by simp)).hasFDerivAt.add
        ((hb y p hp).differentiableAt (by simp)).hasFDerivAt).fderiv
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ (oneChart (α + β) y) p u v -
      fderiv ℝ (oneChart (α + β) y) p v u =
      (D u v - D v u) + (L u v - L v u)
    rw [hd]
    change D u v + L u v - (D v u + L v u) = _
    abel

private lemma pullId (θ : Y → Bil E) : pullTwo θ (id : Y → Y) = θ := by
  funext y
  have hp := (chartAt E y).map_source (mem_chart_source E y)
  have he : coordinates E (id : Y → Y) y y =ᶠ[𝓝 (chartAt E y y)] (id : E → E) := by
    filter_upwards [(chartAt E y).open_target.mem_nhds hp] with z hz
    exact (chartAt E y).right_inv hz
  have hd : tangentLinear E (id : Y → Y) y = ContinuousLinearMap.id ℝ E :=
    he.fderiv_eq.trans (hasFDerivAt_id _).fderiv
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change θ y (tangentLinear E (id : Y → Y) y u)
    (tangentLinear E (id : Y → Y) y v) = θ y u v
  exact congrArg (fun L : E →L[ℝ] E => θ y (L u) (L v)) hd

/-- Postcomposition by a fixed continuous linear map preserves smoothness.
The two normed spaces are explicit so this also applies to spaces of operators. -/
private lemma smoothLinearAfter {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {q : E → U} {x : E} (hq : ContDiffAt ℝ ∞ q x)
    (T : U →L[ℝ] W) : ContDiffAt ℝ ∞ (fun z => T (q z)) x := by
  have hT : ContDiff ℝ ∞ (fun u : U => T u) := T.contDiff
  exact hT.contDiffAt.comp x hq

/- The coordinate product rule applies to covectors and to one slot
of a bilinear form. -/
private lemma slotRule {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a : E → E →L[ℝ] W} {g : E → E} {p : E}
    (ha : ContDiffAt ℝ ∞ a (g p)) (hg : ContDiffAt ℝ ∞ g p) :
    ContDiffAt ℝ ∞ (fun z => (a (g z)).comp (fderiv ℝ g z)) p ∧
    ∀ u v : E,
      fderiv ℝ (fun z => (a (g z)).comp (fderiv ℝ g z)) p u v =
        fderiv ℝ a (g p) (fderiv ℝ g p u) (fderiv ℝ g p v) +
        a (g p) (fderiv ℝ (fderiv ℝ g) p u v) := by
  let L := fderiv ℝ g
  let B : E → E →L[ℝ] W := fun z => (a (g z)).comp (L z)
  have hL : ContDiffAt ℝ ∞ L p := hg.fderiv_right (by simp)
  have hB : ContDiffAt ℝ ∞ B p := (ha.comp p hg).clm_comp hL
  refine ⟨hB, ?_⟩
  intro u v
  have dB := (hB.differentiableAt (by simp)).hasFDerivAt
  have dA := (ha.differentiableAt (by simp)).hasFDerivAt.comp p
    (hg.differentiableAt (by simp)).hasFDerivAt
  have dV := (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp p
    (hL.differentiableAt (by simp)).hasFDerivAt
  have he := ((ContinuousLinearMap.apply ℝ W v).hasFDerivAt.comp p dB).unique
    (dA.clm_apply dV)
  simpa [B, L, add_comm] using DFunLike.congr_fun he u

/-- Differentiate the second slot by first evaluating the two-form
on fixed vectors and then applying the product rule. -/
private lemma lastSlotRule {P B : E → Bil E} {L : E → E →L[ℝ] E}
    {p : E} (hP : ContDiffAt ℝ ∞ P p) (hB : ContDiffAt ℝ ∞ B p)
    (hL : ContDiffAt ℝ ∞ L p)
    (hval : ∀ z v w : E, P z v w = B z v (L z w))
    (u v w : E) :
    fderiv ℝ P p u v w =
      fderiv ℝ B p u v (L p w) + B p v (fderiv ℝ L p u w) := by
  have dPv := (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).hasFDerivAt.comp p
    (hP.differentiableAt (by simp)).hasFDerivAt
  have dPvw := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp p dPv
  have heval : fderiv ℝ (fun z => P z v w) p u = fderiv ℝ P p u v w :=
    congrArg (fun D : E →L[ℝ] ℝ => D u) dPvw.fderiv
  have dB := (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).hasFDerivAt.comp p
    (hB.differentiableAt (by simp)).hasFDerivAt
  have dL := (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp p
    (hL.differentiableAt (by simp)).hasFDerivAt
  have hprod : fderiv ℝ (fun z => B z v (L z w)) p u =
      B p v (fderiv ℝ L p u w) + fderiv ℝ B p u v (L p w) :=
    congrArg (fun D : E →L[ℝ] ℝ => D u) (dB.clm_apply dL).fderiv
  have heq : (fun z => P z v w) = (fun z => B z v (L z w)) :=
    funext (fun z => hval z v w)
  rw [← heval, heq, hprod, add_comm]

/-- The Hessian contributions cancel in the alternating derivative. -/
private lemma closedPullOnModel {θ : E → Bil E} {g : E → E} {p : E}
    (hθ : ContDiffAt ℝ ∞ θ (g p)) (hg : ContDiffAt ℝ ∞ g p)
    (halt : ∀ v w : E, θ (g p) v w = -(θ (g p) w v))
    (hd : closedAt θ (g p)) :
    ContDiffAt ℝ ∞ (pullTwo θ g) p ∧ closedAt (pullTwo θ g) p := by
  let L := fderiv ℝ g
  let B : E → Bil E := fun z => (θ (g z)).comp (L z)
  have hL : ContDiffAt ℝ ∞ L p := hg.fderiv_right (by simp)
  have H := slotRule (W := E →L[ℝ] ℝ) hθ hg
  have hB : ContDiffAt ℝ ∞ B p := H.1
  have hC : ContDiffAt ℝ ∞
      (fun z => (ContinuousLinearMap.compL ℝ E E ℝ).flip (L z)) p :=
    smoothLinearAfter (U := E →L[ℝ] E)
      (W := (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) hL
      (ContinuousLinearMap.compL ℝ E E ℝ).flip
  have hP : ContDiffAt ℝ ∞ (pullTwo θ g) p := hC.clm_comp hB
  have formula (u v w : E) :
      fderiv ℝ (pullTwo θ g) p u v w =
        fderiv ℝ θ (g p) (L p u) (L p v) (L p w) +
        θ (g p) (fderiv ℝ L p u v) (L p w) +
        θ (g p) (L p v) (fderiv ℝ L p u w) := by
    have hstep := lastSlotRule hP hB hL (fun _ _ _ => rfl) u v w
    have hfirst : fderiv ℝ B p u v =
        fderiv ℝ θ (g p) (L p u) (L p v) +
        θ (g p) (fderiv ℝ L p u v) := H.2 u v
    rw [hstep, hfirst]
    rfl
  have hsym (u v : E) : fderiv ℝ L p u v = fderiv ℝ L p v u :=
    hg.isSymmSndFDerivAt (by simp) u v
  refine ⟨hP, ?_⟩
  intro u v w
  rw [formula u v w, formula v u w, formula w u v,
    hd (L p u) (L p v) (L p w), hsym u v, hsym u w, hsym v w,
    halt (L p v) (fderiv ℝ L p w u)]
  abel

private lemma nearTarget {f : Y → Y} (hf : ChartSmooth E f)
    (a b : Y) (x : E) (hx : x ∈ (chartAt E a).target)
    (hb : f ((chartAt E a).symm x) ∈ (chartAt E b).source) :
    ∀ᶠ z in 𝓝 x, f ((chartAt E a).symm z) ∈ (chartAt E b).source := by
  have h : ContinuousAt (fun z => f ((chartAt E a).symm z)) x :=
    hf.1.continuousAt.comp ((chartAt E a).symm.continuousAt hx)
  exact h ((chartAt E b).open_source.mem_nhds hb)

private lemma centerSmooth {f : Y → Y} (hf : ChartSmooth E f) (y : Y) :
    ContDiffAt ℝ ∞ (coordinates E f y (f y)) (chartAt E y y) := by
  apply hf.2 y (f y) _ ((chartAt E y).map_source (mem_chart_source E y))
  rw [(chartAt E y).left_inv (mem_chart_source E y)]
  exact mem_chart_source E _

/-- The chain rule square for passage from fixed charts to the preferred
charts at the point and its image. -/
private lemma frameSquare {f : Y → Y}
    (hi : ChartSmooth E (id : Y → Y)) (hf : ChartSmooth E f)
    (a b : Y) (x : E) (hx : x ∈ (chartAt E a).target)
    (hb : f ((chartAt E a).symm x) ∈ (chartAt E b).source) (v : E) :
    tangentLinear E f ((chartAt E a).symm x)
      (fderiv ℝ (coordinates E (id : Y → Y) a ((chartAt E a).symm x)) x v) =
    fderiv ℝ (coordinates E (id : Y → Y) b
      ((chartAt E b).symm (coordinates E f a b x)))
      (coordinates E f a b x) (fderiv ℝ (coordinates E f a b) x v) := by
  let y := (chartAt E a).symm x
  let r := coordinates E (id : Y → Y) a y
  let s := coordinates E (id : Y → Y) b (f y)
  let g := coordinates E f a b
  let k := coordinates E f y (f y)
  have hr : DifferentiableAt ℝ r x :=
    (hi.2 a y x hx (mem_chart_source E y)).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ g x :=
    (hf.2 a b x hx hb).differentiableAt (by simp)
  have hk : DifferentiableAt ℝ k (r x) :=
    (centerSmooth hf y).differentiableAt (by simp)
  have hy : (chartAt E b).symm (g x) = f y := (chartAt E b).left_inv hb
  have hsrc : (chartAt E b).symm (g x) ∈ (chartAt E (f y)).source := by
    rw [hy]
    exact mem_chart_source E _
  have hs : DifferentiableAt ℝ s (g x) :=
    (hi.2 b (f y) (g x) ((chartAt E b).map_source hb) hsrc).differentiableAt
      (by simp)
  have he : k ∘ r =ᶠ[𝓝 x] s ∘ g := by
    filter_upwards [nearTarget hi a y x hx (mem_chart_source E y),
      nearTarget hf a b x hx hb] with z hz hz'
    change (chartAt E a).symm z ∈ (chartAt E y).source at hz
    change chartAt E (f y)
        (f ((chartAt E y).symm (chartAt E y ((chartAt E a).symm z)))) =
      chartAt E (f y)
        ((chartAt E b).symm (chartAt E b (f ((chartAt E a).symm z))))
    rw [(chartAt E y).left_inv hz, (chartAt E b).left_inv hz']
  have hd := (hk.hasFDerivAt.comp x hr.hasFDerivAt).fderiv.symm.trans
    (he.fderiv_eq.trans (hs.hasFDerivAt.comp x hg.hasFDerivAt).fderiv)
  change fderiv ℝ k (r x) (fderiv ℝ r x v) =
    fderiv ℝ (coordinates E (id : Y → Y) b ((chartAt E b).symm (g x)))
      (g x) (fderiv ℝ g x v)
  rw [hy]
  exact DFunLike.congr_fun hd v

private lemma twoInCharts {f : Y → Y}
    (hi : ChartSmooth E (id : Y → Y)) (hf : ChartSmooth E f)
    (θ : Y → Bil E) (a b : Y) (x : E)
    (hx : x ∈ (chartAt E a).target)
    (hb : f ((chartAt E a).symm x) ∈ (chartAt E b).source) :
    twoChart (pullTwo θ f) a =ᶠ[𝓝 x]
      pullTwo (twoChart θ b) (coordinates E f a b) := by
  filter_upwards [(chartAt E a).open_target.mem_nhds hx,
    nearTarget hf a b x hx hb] with z hz hy
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have hpoint : f ((chartAt E a).symm z) =
      (chartAt E b).symm (coordinates E f a b z) :=
    ((chartAt E b).left_inv hy).symm
  have hu := congrArg₂ (fun (p : Y) (w : E) => θ p w) hpoint
    (frameSquare hi hf a b z hz hy u)
  have hv := frameSquare hi hf a b z hz hy v
  have hval := congrArg₂ (fun (l : E →L[ℝ] ℝ) (w : E) => l w) hu hv
  exact hval

private lemma pullClosed {f : Y → Y}
    (hi : ChartSmooth E (id : Y → Y)) (hf : ChartSmooth E f)
    {θ : Y → Bil E} (hθ : SmoothClosed θ) : SmoothClosed (pullTwo θ f) := by
  constructor
  · intro y u v
    exact hθ.1 (f y) (tangentLinear E f y u) (tangentLinear E f y v)
  intro a x hx
  let b := f ((chartAt E a).symm x)
  let g := coordinates E f a b
  have hb : f ((chartAt E a).symm x) ∈ (chartAt E b).source :=
    mem_chart_source E b
  have hg : ContDiffAt ℝ ∞ g x := hf.2 a b x hx hb
  obtain ⟨ha, hd⟩ := hθ.2 b (g x) ((chartAt E b).map_source hb)
  have halt (u v : E) : twoChart θ b (g x) u v = -(twoChart θ b (g x) v u) := by
    let y := (chartAt E b).symm (g x)
    let T := fderiv ℝ (coordinates E (id : Y → Y) b y) (g x)
    exact hθ.1 y (T u) (T v)
  have H := closedPullOnModel ha hg halt hd
  have he := twoInCharts hi hf θ a b x hx hb
  refine ⟨H.1.congr_of_eventuallyEq he, ?_⟩
  unfold closedAt
  rw [he.fderiv_eq]
  exact H.2

private lemma tangentInjective {f k : Y → Y}
    (hf : ChartSmooth E f) (hk : ChartSmooth E k)
    (hleft : ∀ y, k (f y) = y) (y : Y) :
    Function.Injective (tangentLinear E f y) := by
  let p := chartAt E y y
  let g := coordinates E f y (f y)
  let j := coordinates E k (f y) y
  have hp : p ∈ (chartAt E y).target :=
    (chartAt E y).map_source (mem_chart_source E y)
  have hy : (chartAt E y).symm p = y :=
    (chartAt E y).left_inv (mem_chart_source E y)
  have hb : f ((chartAt E y).symm p) ∈ (chartAt E (f y)).source := by
    rw [hy]
    exact mem_chart_source E _
  have hgp : g p = chartAt E (f y) (f y) := by
    change chartAt E (f y) (f ((chartAt E y).symm p)) = _
    rw [hy]
  have dg : DifferentiableAt ℝ g p :=
    (centerSmooth hf y).differentiableAt (by simp)
  have dj : DifferentiableAt ℝ j (g p) := by
    have h := centerSmooth hk (f y)
    rw [hleft y] at h
    rw [hgp]
    exact h.differentiableAt (by simp)
  have he : j ∘ g =ᶠ[𝓝 p] (id : E → E) := by
    filter_upwards [(chartAt E y).open_target.mem_nhds hp,
      nearTarget hf y (f y) p hp hb] with z hz hfy
    change chartAt E y (k ((chartAt E (f y)).symm
      (chartAt E (f y) (f ((chartAt E y).symm z))))) = z
    rw [(chartAt E (f y)).left_inv hfy, hleft, (chartAt E y).right_inv hz]
  have hd : (fderiv ℝ j (g p)).comp (tangentLinear E f y) =
      ContinuousLinearMap.id ℝ E :=
    (dj.hasFDerivAt.comp p dg.hasFDerivAt).fderiv.symm.trans
      (he.fderiv_eq.trans (hasFDerivAt_id _).fderiv)
  have hl : Function.LeftInverse (fderiv ℝ j (g p)) (tangentLinear E f y) :=
    fun v => DFunLike.congr_fun hd v
  exact hl.injective

private lemma chartSmoothOfSmooth [IsManifold 𝓘(ℝ,E) ∞ Y]
    {f : Y → Y} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f) : ChartSmooth E f := by
  refine ⟨hf.continuous, ?_⟩
  intro a b x hx hy
  have hi : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E a).symm x := by
    refine ContMDiffOn.contMDiffAt ?_ ((chartAt E a).open_target.mem_nhds hx)
    exact contMDiffOn_chart_symm
  have ho : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E b)
      (f ((chartAt E a).symm x)) := by
    refine ContMDiffOn.contMDiffAt ?_ ((chartAt E b).open_source.mem_nhds hy)
    exact contMDiffOn_chart
  exact contMDiffAt_iff_contDiffAt.mp (ho.comp x ((hf _).comp x hi))

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) 1 Y]

omit [FiniteDimensional ℂ E] in
private lemma holomorphicTangent {f : Y → Y} (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) f)
    (y : Y) (v : E) :
    tangentLinear E f y (Complex.I • v) = Complex.I • tangentLinear E f y v := by
  have hi : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E)
      (fun z : E => (chartAt E y).symm z) (chartAt E y y) :=
    mdifferentiableAt_atlas_symm (I := 𝓘(ℂ,E)) (ChartedSpace.chart_mem_atlas y)
      ((chartAt E y).map_source (mem_chart_source E y))
  have ho : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) (fun u : Y => chartAt E (f y) u)
      (f ((chartAt E y).symm (chartAt E y y))) := by
    rw [(chartAt E y).left_inv (mem_chart_source E y)]
    exact mdifferentiableAt_atlas (I := 𝓘(ℂ,E))
      (ChartedSpace.chart_mem_atlas (f y)) (mem_chart_source E (f y))
  have hd : DifferentiableAt ℂ (coordinates E f y (f y)) (chartAt E y y) :=
    mdifferentiableAt_iff_differentiableAt.mp
      (ho.comp (chartAt E y y) ((hf _).comp (chartAt E y y) hi))
  unfold tangentLinear
  rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact map_smul (fderiv ℂ (coordinates E f y (f y)) (chartAt E y y)) Complex.I v

private lemma kahlerOfBihol (f : Y ≃ Y)
    (hhol : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) f)
    (hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f) (hk : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f.symm)
    {η : Y → Bil E} (hη : IsKahler η) : IsKahler (pullTwo η f) := by
  let _ : IsManifold 𝓘(ℝ,E) ∞ Y :=
    NonlinearHodge.PaperGeometry.Submersion.underlyingRealManifold (E := E) (X := Y)
  have hf := chartSmoothOfSmooth hs
  have hi : ChartSmooth E (id : Y → Y) := chartSmoothOfSmooth contMDiff_id
  have hc := holomorphicTangent hhol
  refine ⟨pullClosed hi hf hη.1, ?_, ?_⟩
  · intro y u v
    change η (f y) (tangentLinear E f y (Complex.I • u))
        (tangentLinear E f y (Complex.I • v)) =
      η (f y) (tangentLinear E f y u) (tangentLinear E f y v)
    rw [hc y u, hc y v]
    exact hη.2.1 (f y) _ _
  · intro y v hv
    have hinj := tangentInjective hf (chartSmoothOfSmooth hk) f.symm_apply_apply y
    have hn : tangentLinear E f y v ≠ 0 := by
      intro he
      exact hv (hinj (he.trans (map_zero (tangentLinear E f y)).symm))
    change 0 < η (f y) (tangentLinear E f y v)
      (tangentLinear E f y (Complex.I • v))
    rw [hc y v]
    exact hη.2.2 (f y) _ hn

omit [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 Y] in
private lemma selfInClass (w : Y → Bil E) (hw : IsKahler w) : w ∈ H0 w := by
  let β : Y → E →L[ℝ] ℝ := fun _ => 0
  have hc (a : Y) : oneChart β a = fun _ => 0 := by
    funext z
    ext
    rfl
  refine ⟨hw, β, ?_, ?_⟩
  · intro a z _
    rw [hc]
    exact contDiffAt_const
  · rw [sub_self]
    funext y
    simp [exteriorOne,hc]

private lemma pullClass (f : Y ≃ Y)
    (hhol : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) f)
    (hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f) (hk : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f.symm)
    (F : ℝ × Y → Y) (hF : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ F)
    (h0 : ∀ y, F (0,y) = y) (h1 : ∀ y, F (1,y) = f y)
    {w η : Y → Bil E} (hη : η ∈ H0 w) : pullTwo η f ∈ H0 w := by
  obtain ⟨hη,α,hα,ha⟩ := hη
  obtain ⟨β,_,hβ,hb⟩ := smoothGlobalPrimitive (E := E) (Y := Y)
    Set.univ (by infer_instance) isOpen_univ (Set.subset_univ _) F hF.contMDiffOn η hη.1
  have hi : (fun y => F (0,y)) = id := funext h0
  have hf : (fun y => F (1,y)) = f := funext h1
  rw [hi,hf,pullId] at hb
  obtain ⟨had,hadd⟩ := addOne hβ hα
  refine ⟨kahlerOfBihol f hhol hs hk hη,β + α,had,?_⟩
  rw [hadd,hb,← ha]
  abel

end DeRhamPull

open DeRhamPull

/-- Pullback by a smoothly isotopic holomorphic diffeomorphism preserves
every representative in the reference de Rham class. -/
theorem autZero_pull_class (Y : ComplexManifold) :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    ∀ (w0 : Y.carrier → Bil Y.model), IsKahler w0 →
      (∀ g ∈ autZero Y, ∃ F : ℝ × Y.carrier → Y.carrier,
        ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Y.model)) 𝓘(ℝ,Y.model) ∞ F ∧
        (∀ y, F (0,y) = y) ∧ (∀ y, F (1,y) = g.val y)) →
      w0 ∈ H0 w0 ∧ ∀ g ∈ autZero Y, ∀ η ∈ H0 w0, pullTwo η g.val ∈ H0 w0 := by
  let _ : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  let _ : IsScalarTower ℝ ℂ Y.model := by
    constructor
    intro a b v
    rw [Algebra.smul_def a b]
    exact mul_smul (algebraMap ℝ ℂ a) b v
  intro w0 hw hh
  refine ⟨selfInClass w0 hw, ?_⟩
  intro g hg η hη
  obtain ⟨F,hF,h0,h1⟩ := hh g hg
  have ha : g ∈ automorphisms Y := by
    obtain ⟨u,_,hu⟩ := hg
    rw [← hu]
    exact u.property
  have hr : Definition55.RealDiffeomorphism Y Y g.val := g.property
  exact pullClass g.val ha.1 hr.1 hr.2 F hF h0 h1 hη

/-- In particular the entire orbit of the reference form belongs to H0. -/
theorem autZero_pull_mem (Y : ComplexManifold) [CompactSpace Y.carrier] :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    ∀ (w0 : Y.carrier → Bil Y.model), IsKahler w0 →
      (∀ g ∈ autZero Y, ∃ F : ℝ × Y.carrier → Y.carrier,
        ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Y.model)) 𝓘(ℝ,Y.model) ∞ F ∧
        (∀ y, F (0,y) = y) ∧ (∀ y, F (1,y) = g.val y)) →
      w0 ∈ H0 w0 ∧ ∀ g ∈ autZero Y, pullTwo w0 g.val ∈ H0 w0 := by
  intro w0 hw hh
  obtain ⟨hself,hpull⟩ := autZero_pull_class Y w0 hw hh
  exact ⟨hself,fun g hg => hpull g hg w0 hself⟩

end ComplexFiberBundle.Geometry.Mabuchi
end

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass
open NzLean.NonlinearHarmonicMetrics.ClosedAutomorphismSubgroupInDiff
open NzLean.NonlinearHarmonicMetrics.JointSmoothMetricPullback
open NzLean.NonlinearHarmonicMetrics.KahlerMetricRealization

namespace ComplexFiberBundle.Geometry.Mabuchi

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
universe u

namespace PullOrbitTopology

/-- A closed orbit map whose kernel relation is right invariant opens
onto the range. -/
lemma open_range {D Z : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [TopologicalSpace Z] {a : D → Z} (hc : IsClosedMap a)
    (hr : ∀ x y, a x = a y → ∀ z, a (x*z) = a (y*z)) :
    IsOpenMap (fun g => (⟨a g,g,rfl⟩ : ↥(Set.range a))) := by
  intro U hU
  have hopen : IsOpen (a ⁻¹' (a '' U)) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨y,hy,he⟩ := hx
    have ht : Continuous (fun z => y * (x⁻¹ * z)) :=
      continuous_const.mul (continuous_const.mul continuous_id)
    have hm : y * (x⁻¹ * x) ∈ U := by simpa using hy
    filter_upwards [ht.continuousAt (hU.mem_nhds hm)] with z hz
    exact ⟨_,hz,by simpa only [mul_inv_cancel_left] using hr _ _ he (x⁻¹ * z)⟩
  apply isOpen_induced_iff.mpr
  refine ⟨_,(hc _ hopen.isClosed_compl).isOpen_compl,?_⟩
  ext z
  obtain ⟨_,x,rfl⟩ := z
  constructor
  · intro hx
    have hy : a x ∈ a '' U := by
      by_contra h
      exact hx ⟨x,h,rfl⟩
    obtain ⟨y,hy,he⟩ := hy
    exact ⟨y,hy,Subtype.ext he⟩
  · rintro ⟨y,hy,he⟩ ⟨z,hz,he'⟩
    exact hz ⟨y,hy,(congrArg Subtype.val he).trans he'.symm⟩

section Charts
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) 1 X]

omit [IsScalarTower ℝ ℂ E] in
lemma in_chart {f : X → X} (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) f)
    {a b : X} {z : E} (h : InCharts E f a b z) :
    DifferentiableAt ℂ (coordinates E f a b) z := by
  have hi : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E)
      (fun s : E => (chartAt E a).symm s) z :=
    mdifferentiableAt_atlas_symm (I := 𝓘(ℂ,E)) (ChartedSpace.chart_mem_atlas a) h.1
  have ho : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) (fun y : X => chartAt E b y)
      (f ((chartAt E a).symm z)) :=
    mdifferentiableAt_atlas (I := 𝓘(ℂ,E)) (ChartedSpace.chart_mem_atlas b) h.2
  exact mdifferentiableAt_iff_differentiableAt.mp (ho.comp z ((hf _).comp z hi))

lemma complex_linear {f : X → X} (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) f) :
    RespectsJ E f := by
  intro a b z ha hb v
  have hd := (in_chart hf (a := a) (b := b) (z := z) ⟨ha,hb⟩).hasFDerivAt.restrictScalars ℝ
  rw [hd.fderiv]
  exact map_smul (fderiv ℂ (coordinates E f a b) z) Complex.I v

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [IsManifold 𝓘(ℂ,E) 1 X] in
lemma pull_id (w : X → Bil E) : pullTwo w (id : X → X) = w := by
  funext y
  have hp := (chartAt E y).map_source (mem_chart_source E y)
  have he : coordinates E (id : X → X) y y =ᶠ[𝓝 (chartAt E y y)] (id : E → E) := by
    filter_upwards [(chartAt E y).open_target.mem_nhds hp] with z hz
    exact (chartAt E y).right_inv hz
  have hd : tangentLinear E (id : X → X) y = ContinuousLinearMap.id ℝ E :=
    he.fderiv_eq.trans (hasFDerivAt_id _).fderiv
  ext u v
  exact congrArg (fun L : E →L[ℝ] E => w y (L u) (L v)) hd

lemma pull_comp {f g : X → X} (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) f)
    (hg : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) g) (w : X → Bil E) :
    pullTwo w (g ∘ f) = pullTwo (pullTwo w g) f := by
  funext y
  have ht (u : X → X) (x : X) : InCharts E u x (u x) (chartAt E x x) := by
    refine ⟨(chartAt E x).map_source (mem_chart_source E x),?_⟩
    rw [(chartAt E x).left_inv (mem_chart_source E x)]
    exact mem_chart_source _ _
  let p := chartAt E y y
  let F := coordinates E f y (f y)
  let H := coordinates E g (f y) (g (f y))
  have hp : F p = chartAt E (f y) (f y) := by
    unfold F coordinates p
    rw [(chartAt E y).left_inv (mem_chart_source E y)]
  have hF : DifferentiableAt ℝ F p :=
    ((in_chart hf (ht f y)).hasFDerivAt.restrictScalars ℝ).differentiableAt
  have hH : HasFDerivAt H (tangentLinear E g (f y)) (F p) := by
    rw [hp]
    exact ((in_chart hg (ht g (f y))).hasFDerivAt.restrictScalars ℝ).differentiableAt.hasFDerivAt
  have hd : tangentLinear E (g ∘ f) y =
      (tangentLinear E g (f y)).comp (tangentLinear E f y) := by
    apply HasFDerivAt.fderiv
    apply (hH.comp p hF.hasFDerivAt).congr_of_eventuallyEq
    have hc : ContinuousAt (fun z : E => f ((chartAt E y).symm z)) p :=
      hf.continuous.continuousAt.comp ((chartAt E y).symm.continuousAt (ht f y).1)
    filter_upwards [hc ((chartAt E (f y)).open_source.mem_nhds (ht f y).2)] with z hz
    simp only [coordinates,F,H,Function.comp_apply,(chartAt E (f y)).left_inv hz]
  ext u v
  exact congrArg (fun L : E →L[ℝ] E => w (g (f y)) (L u) (L v)) hd

end Charts

section Group
variable (Y : ComplexManifold.{u}) (G : Subgroup (Diffeos Y))
  (hsub : (G : Set (Diffeos Y)) ⊆ autZero Y)

local instance realModel : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
local instance scalarModel : IsScalarTower ℝ ℂ Y.model := by
  constructor
  intro a b v
  rw [Algebra.smul_def a b]
  exact mul_smul (algebraMap ℝ ℂ a) b v
local instance atlas : IsManifold 𝓘(ℂ,Y.model) ⊤ Y.carrier := Y.smoothAtlas
local instance diffTop : TopologicalSpace (Diffeos Y) :=
  ClosedAutomorphismSubgroupInDiff.smoothTopology Y

include hsub in
lemma hol (g : ↥G) : g.val ∈ automorphisms Y := by
  obtain ⟨f,_,hf⟩ := hsub g.property
  rw [← hf]
  exact f.property

lemma smooth {f : Y.carrier → Y.carrier}
    (hf : MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) f) :
    SmoothInCharts Y.model f := by
  intro a b z h
  let U := {y : Y.model | InCharts Y.model f a b y}
  let F := coordinates Y.model f a b
  have hu : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hc : ContinuousAt (fun s : Y.model => f ((chartAt Y.model a).symm s)) x :=
      hf.continuous.continuousAt.comp ((chartAt Y.model a).symm.continuousAt hx.1)
    exact Filter.inter_mem ((chartAt Y.model a).open_target.mem_nhds hx.1)
      (hc ((chartAt Y.model b).open_source.mem_nhds hx.2))
  have hd : ∀ y ∈ U, DifferentiableAt ℂ F y := fun y hy => in_chart hf hy
  have hj : HolomorphicJetLimits.Joint (𝓝 ()) U (fun _ => F) F :=
    fun y hy => (hd y hy).continuousAt.tendsto.comp tendsto_snd
  exact (HolomorphicJetLimits.realJetLimit hu hj (Eventually.of_forall fun _ => hd) z h).1

def asSmooth (g : ↥G) : SmoothDiffeomorphism Y.model Y.carrier where
  homeo := ⟨g.val.val, (hol Y G hsub g).1.continuous, (hol Y G hsub g).2.continuous⟩
  forward := smooth Y (hol Y G hsub g).1
  backward := smooth Y (hol Y G hsub g).2
/-- Match the order-zero, order-one and higher-order generators in the
two presentations of the smooth compact-open topology. -/
lemma patch_open (a b : Y.carrier) (k : ℕ) (K : Set Y.model)
    (hK : IsCompact K) (hi : K ⊆ (chartAt Y.model a).target)
    (U : Set (ContinuousMultilinearMap ℝ (fun _ : Fin k => Y.model) Y.model)) (hU : IsOpen U) :
    IsOpen {g : Diffeos Y | ∀ y ∈ (chartAt Y.model a).symm '' K,
      g.val y ∈ (chartAt Y.model b).source ∧
      iteratedFDeriv ℝ k (inCharts Y a b g.val) (chartAt Y.model a y) ∈ U} := by
  let D := (chartAt Y.model a).symm '' K
  have hc : IsCompact D :=
    hK.image_of_continuousOn ((chartAt Y.model a).continuousOn_symm.mono hi)
  have hd : D ⊆ (chartAt Y.model a).source := by
    rintro _ ⟨x,hx,rfl⟩
    exact (chartAt Y.model a).map_target (hi hx)
  apply isOpen_generateFrom_of_mem (g := smoothGenerators Y)
  refine ⟨a,b,D,hc,hd,?_⟩
  match k with
  | 0 =>
    right; left
    let e := (continuousMultilinearCurryFin0 ℝ Y.model Y.model).symm
    refine ⟨e ⁻¹' U, hU.preimage e.continuous,?_⟩
    ext g
    apply forall_congr'
    intro x
    apply forall_congr'
    intro hx
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, inCharts,
      (chartAt Y.model a).left_inv (hd hx)]
    rfl
  | 1 =>
    left
    let e := (continuousMultilinearCurryRightEquiv' ℝ 0 Y.model Y.model).symm
    let d := (continuousMultilinearCurryFin0 ℝ Y.model (Y.model →L[ℝ] Y.model)).symm
    refine ⟨(e ∘ d) ⁻¹' U,hU.preimage (e.continuous.comp d.continuous),?_⟩
    ext g
    simp only [Set.mem_ofPred_eq,
      iteratedFDeriv_succ_eq_comp_right,iteratedFDeriv_zero_eq_comp]
    rfl
  | n + 2 => exact Or.inr (Or.inr ⟨n,U,hU,rfl⟩)

lemma continuous_smooth : Continuous (asSmooth Y G hsub) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨a,b,k,K,U,hK,hU,rfl⟩
  by_cases hi : K ⊆ (chartAt Y.model a).target
  · let W := {g : Diffeos Y | ∀ y ∈ (chartAt Y.model a).symm '' K,
      g.val y ∈ (chartAt Y.model b).source ∧
      iteratedFDeriv ℝ k (inCharts Y a b g.val) (chartAt Y.model a y) ∈ U}
    have he : (asSmooth Y G hsub) ⁻¹' (coordinatePatch a b k K U) =
        (Subtype.val : ↥G → Diffeos Y) ⁻¹' W := by
      ext g
      constructor
      · intro hx y hy
        obtain ⟨x,hx',rfl⟩ := hy
        rw [(chartAt Y.model a).right_inv (hi hx')]
        exact ⟨(hx x hx').1.2,(hx x hx').2⟩
      · intro hx x hx'
        have h := hx _ ⟨x,hx',rfl⟩
        rw [(chartAt Y.model a).right_inv (hi hx')] at h
        exact ⟨⟨hi hx',h.1⟩,h.2⟩
    rw [he]
    exact (patch_open Y a b k K hK hi U hU).preimage continuous_subtype_val
  · have he : (asSmooth Y G hsub) ⁻¹' (coordinatePatch a b k K U) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro g hg
      exact hi fun x hx => (hg x hx).1.1
    rw [he]
    exact isOpen_empty
local instance formTop (w0 : Y.carrier → Bil Y.model) : TopologicalSpace ↥(H0 w0) :=
  KahlerMetricRealization.smoothTopology (H0 w0)

lemma continuous_orbit (w0 : Y.carrier → Bil Y.model) (a : ↥G → ↥(H0 w0))
    (ha : ∀ g, (a g).val = pullTwo w0 g.val.val) (e : (a 1).val = w0)
    (hs : (G : Set (Diffeos Y)) ⊆ autZero Y) :
    Continuous a := by
  let : FiniteDimensional ℝ Y.model := FiniteDimensional.trans ℝ ℂ Y.model
  let : TopologicalSpace (Metrics Y.model Y.carrier) :=
    KahlerMetricRealization.smoothTopology (RiemannianMetrics Y.model Y.carrier)
  have cid : RespectsJ Y.model (id : Y.carrier → Y.carrier) :=
    complex_linear mdifferentiable_id
  let R := realization cid w0
  have he : Topology.IsEmbedding R := realization_isEmbedding cid w0
  apply he.isInducing.continuous_iff.mpr
  have hEq : R ∘ a = fun g => metricPullback (asSmooth Y G hs g, R (a 1)) := by
    funext g
    apply Subtype.ext
    change r (a g).val = pullTwo (r (a 1).val) g.val.val
    rw [ha,e,r_pull (complex_linear (hol Y G hs g).1)]
  rw [hEq]
  have hm : Continuous (metricPullback (E := Y.model) (Y := Y.carrier)) :=
    continuous_metricPullback
  exact hm.comp ((continuous_smooth Y G hs).prodMk continuous_const)
end Group
end PullOrbitTopology

open PullOrbitTopology

/-- The direct pullback orbit in the smooth topology on the de Rham
class. Properness on compact sets of pairs gives closedness by the
compact-intersection criterion, even without a countability assumption. -/
theorem pullOrbitContinuousClosed (Y : ComplexManifold.{u}) [CompactSpace Y.carrier]
    (G : Subgroup (Diffeos Y))
    (hsub : (G : Set (Diffeos Y)) ⊆ autZero Y)
    (hclosed : letI : TopologicalSpace (Diffeos Y) :=
                 ClosedAutomorphismSubgroupInDiff.smoothTopology Y
               IsClosed ((Subtype.val : ↥(autZero Y) → Diffeos Y) ⁻¹'
                 (G : Set (Diffeos Y)))) :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    letI : TopologicalSpace (Diffeos Y) := ClosedAutomorphismSubgroupInDiff.smoothTopology Y
    ∀ [IsTopologicalGroup ↥G] (w0 : Y.carrier → Bil Y.model), IsKahler w0 →
      letI : TopologicalSpace ↥(H0 w0) := KahlerMetricRealization.smoothTopology (H0 w0)
      ∀ a : ↥G → ↥(H0 w0), (∀ g, (a g).val = pullTwo w0 g.val.val) →
        Continuous a ∧ IsClosedMap a ∧ IsOpenMap (fun g => (⟨a g,g,rfl⟩ : ↥(Set.range a))) := by
  let : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  let : TopologicalSpace (Diffeos Y) := ClosedAutomorphismSubgroupInDiff.smoothTopology Y
  let : IsScalarTower ℝ ℂ Y.model := by
    constructor
    intro t b v
    rw [Algebra.smul_def t b]
    exact mul_smul (algebraMap ℝ ℂ t) b v
  let : IsManifold 𝓘(ℂ,Y.model) ⊤ Y.carrier := Y.smoothAtlas
  refine fun _ w0 hw0 => ?_
  let : TopologicalSpace ↥(H0 w0) := KahlerMetricRealization.smoothTopology (H0 w0)
  refine fun a ha => ?_
  have e : (a 1).val = w0 := (ha 1).trans (pull_id w0)
  have hc := continuous_orbit Y G w0 a ha e hsub
  have hcl : IsClosedMap a := by
    intro F hF
    apply (kahler_isClosed_iff_compact_inter w0 hw0 (a '' F)).mpr
    intro D hD
    let C : Set (↥(H0 w0) × ↥(H0 w0)) := {a 1} ×ˢ D
    let P : Set (↥G × ↥(H0 w0)) :=
      {p | ∃ k : ↥(H0 w0), (p.2,k) ∈ C ∧ k.val = pullTwo p.2.val p.1.val.val}
    have hP : IsCompact P :=
      ProperKahlerPullback.isCompact_pullbackPairs Y G hsub hclosed w0 hw0 C
        (isCompact_singleton.prod hD)
    have he : (a ∘ Prod.fst) '' (P ∩ (Prod.fst ⁻¹' F)) = (a '' F) ∩ D := by
      ext η
      constructor
      · rintro ⟨⟨g,u⟩,⟨⟨k,⟨hu,hk⟩,he⟩,hg⟩,rfl⟩
        have hu' : u = a 1 := hu
        have he' : k.val = pullTwo u.val g.val.val := he
        rw [hu',e,← ha] at he'
        have hkg : k = a g := Subtype.ext he'
        exact ⟨⟨g,hg,rfl⟩,(show a g ∈ D from hkg ▸ hk)⟩
      · rintro ⟨⟨g,hg,rfl⟩,hk⟩
        refine ⟨(g,a 1),⟨⟨a g,⟨rfl,hk⟩,?_⟩,hg⟩,rfl⟩
        change (a g).val = pullTwo (a 1).val g.val.val
        rw [e,ha]
    rw [← he]
    exact (hP.inter_right (hF.preimage continuous_fst)).image (hc.comp continuous_fst)
  refine ⟨hc,hcl,open_range hcl ?_⟩
  have hm (g z : ↥G) : (a (g*z)).val = pullTwo (a g).val z.val.val := by
    rw [ha,ha]
    exact pull_comp (hol Y G hsub z).1 (hol Y G hsub g).1 w0
  intro x y hxy z
  apply Subtype.ext
  rw [hm,hm,hxy]

end ComplexFiberBundle.Geometry.Mabuchi
end
