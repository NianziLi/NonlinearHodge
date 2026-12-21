import NonlinearBKNMorphism.Algebra.LieTheory.RealFormDifferentialExtension
import NonlinearBKNMorphism.Algebra.LieTheory.LocalHolomorphicIntegration
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
Li–Sheng, arXiv:2602.13838v3, Associated bundles, Definition 2.34.
The differential extension uses the adjoint bracket. Local integration
uses the bracket computed from the left translation frame. Differentiating
left translation as right translation composed with conjugation identifies
these conventions in the same identity chart.
-/

noncomputable section

open Set Filter Topology TopologicalSpace ChartedSpace IsManifold
open scoped Manifold ContDiff
open NzLean.Algebra.RealFormDifferentialExtension
open NzLean.Algebra.LocalHolomorphicIntegration

namespace ComplexFiberBundle.Algebra.LieGroups.CentralExtension

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

def unitPoint (E G : Type*) [TopologicalSpace E] [TopologicalSpace G]
    [One G] [ChartedSpace E G] : E := chartAt E (1 : G) 1

def unitExpression (E F : Type*) [TopologicalSpace E] [TopologicalSpace F]
    {G H : Type*} [TopologicalSpace G] [TopologicalSpace H] [One G] [One H]
    [ChartedSpace E G] [ChartedSpace F H] (f : G → H) (x : E) : F :=
  chartAt F (1 : H) (f ((chartAt E (1 : G)).symm x))

theorem tendValue {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {x : X} {y : Y} (h : ContinuousAt f x) (e : f x = y) :
    Tendsto f (𝓝 x) (𝓝 y) := by
  rw [← e]
  exact h

theorem backAt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ e.source) :
    Tendsto e.symm (𝓝 (e x)) (𝓝 x) :=
  tendValue (e.symm.continuousAt (e.map_source hx)) (e.left_inv hx)

theorem diffNear {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E}
    (h : ContDiffAt 𝕜 ∞ f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f y := by
  have h₂ : ContDiffAt 𝕜 2 f x := h.of_le (by decide)
  have he : ∀ᶠ y in 𝓝 x, ContDiffAt 𝕜 2 f y := by
    apply h₂.eventually
    all_goals decide
  exact he.mono fun _ hy => hy.differentiableAt (by decide)

theorem diffSliceNear {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {m : E × E → F} {p : E × E} (h : ContDiffAt 𝕜 ∞ m p) :
    ∀ᶠ q in 𝓝 p, DifferentiableAt 𝕜 (fun y => m (q.1,y)) q.2 := by
  filter_upwards [diffNear h] with q hq
  have c : DifferentiableAt 𝕜 (fun _ : E => q.1) q.2 := by
    apply differentiableAt_const
  exact hq.comp q.2 (c.prodMk differentiableAt_id)

theorem pairCoordinates (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G]
    (f : G × G → G)
    (h : ContMDiff ((𝓘(𝕜,E)).prod (𝓘(𝕜,E))) 𝓘(𝕜,E) ∞ f)
    (x y z : G) (e : f (x,y) = z) :
    ContDiffAt 𝕜 ∞ (fun p : E × E => chartAt E z
      (f ((chartAt E x).symm p.1,(chartAt E y).symm p.2)))
      (chartAt E x x,chartAt E y y) := by
  have t := h (x,y)
  rw [contMDiffAt_iff] at t
  have d := t.2.contDiffAt (by
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro w _
    exact ⟨w,rfl⟩)
  change ContDiffAt 𝕜 ∞ (fun p : E × E => chartAt E (f (x,y))
    (f ((chartAt E x).symm p.1,(chartAt E y).symm p.2)))
    (chartAt E x x,chartAt E y y) at d
  rw [e] at d
  exact d

section Mixed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def slot (m : E × E → E) (a x : E) : E →L[ℂ] E :=
  fderiv ℂ (fun y => m (x,y)) a

private def atVec (v : E) : (E →L[ℂ] E) →L[ℂ] E :=
  (ContinuousLinearMap.id ℂ (E →L[ℂ] E)).flip v

private theorem slotDiff {m : E × E → E} {a : E}
    (h : ContDiffAt ℂ ∞ m (a,a)) : DifferentiableAt ℂ (slot m a) a := by
  have d : ContDiffAt ℂ 1 (slot m a) a :=
    ContDiffAt.fderiv (f := fun x y => m (x,y)) (g := fun _ => a)
      h contDiffAt_const (by decide)
  exact d.differentiableAt (by decide)

private theorem swapSmooth {m : E × E → E} {a : E}
    (h : ContDiffAt ℂ ∞ m (a,a)) :
    ContDiffAt ℂ ∞ (fun p : E × E => m (p.2,p.1)) (a,a) :=
  h.comp (a,a) (contDiffAt_snd.prodMk contDiffAt_fst)

private theorem mixedSlots [FiniteDimensional ℂ E] {m : E × E → E} {a : E}
    (h : ContDiffAt ℂ ∞ m (a,a)) (u v : E) :
    fderiv ℂ (slot (fun p => m (p.2,p.1)) a) a u v =
      fderiv ℂ (slot m a) a v u := by
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let i : E →L[ℂ] (E × E) := (ContinuousLinearMap.id ℂ E).prod (0 : E →L[ℂ] E)
  let j : E →L[ℂ] (E × E) := (0 : E →L[ℂ] E).prod (ContinuousLinearMap.id ℂ E)
  let L := slot m a
  let R := slot (fun p : E × E => m (p.2,p.1)) a
  have di (x : E) : HasFDerivAt (fun y : E => (y,x)) i a := by
    have c : HasFDerivAt (fun _ : E => x) (0 : E →L[ℂ] E) a := by
      apply hasFDerivAt_const
    exact (hasFDerivAt_id a).prodMk c
  have dj (x : E) : HasFDerivAt (fun y : E => (x,y)) j a := by
    have c : HasFDerivAt (fun _ : E => x) (0 : E →L[ℂ] E) a := by
      apply hasFDerivAt_const
    exact c.prodMk (hasFDerivAt_id a)
  have ti : Tendsto (fun x : E => (x,a)) (𝓝 a) (𝓝 (a,a)) := (di a).continuousAt
  have tj : Tendsto (fun x : E => (a,x)) (𝓝 a) (𝓝 (a,a)) := (dj a).continuousAt
  have hs : ContDiffAt ℂ ∞ (fun z : (E × E) × (E × E) => z.2)
      ((a,a),(a,a)) := contDiffAt_snd
  have h₀ : ContDiffAt ℂ ∞ (Function.uncurry (fun _ : E × E => m))
      ((a,a),(a,a)) := h.comp ((a,a),(a,a)) hs
  have h₁ : ContDiffAt ℂ 1 (fderiv ℂ m) (a,a) :=
    ContDiffAt.fderiv (f := fun _ : E × E => m) (g := fun z => z)
      h₀ contDiffAt_id (by decide)
  have dm := (h₁.differentiableAt (by decide)).hasFDerivAt
  have le : (fun x => L x u) =ᶠ[𝓝 a] (fun x => fderiv ℂ m (x,a) (j u)) := by
    filter_upwards [ti.eventually (diffNear h)] with x hx
    have d : HasFDerivAt (fun y => m (x,y)) ((fderiv ℂ m (x,a)).comp j) a :=
      hx.hasFDerivAt.comp a (dj x)
    exact DFunLike.congr_fun d.fderiv u
  have re : (fun x => R x v) =ᶠ[𝓝 a] (fun x => fderiv ℂ m (a,x) (i v)) := by
    filter_upwards [tj.eventually (diffNear h)] with x hx
    have d : HasFDerivAt (fun y => m (y,x)) ((fderiv ℂ m (a,x)).comp i) a :=
      hx.hasFDerivAt.comp a (di x)
    exact DFunLike.congr_fun d.fderiv v
  have dmi : HasFDerivAt (fderiv ℂ m ∘ (fun x : E => (x,a)))
      ((fderiv ℂ (fderiv ℂ m) (a,a)).comp i) a := by
    apply HasFDerivAt.comp
    · exact dm
    · exact di a
  have dmj : HasFDerivAt (fderiv ℂ m ∘ (fun x : E => (a,x)))
      ((fderiv ℂ (fderiv ℂ m) (a,a)).comp j) a := by
    apply HasFDerivAt.comp
    · exact dm
    · exact dj a
  have dl₀ := (ContinuousLinearMap.apply ℂ E (j u)).hasFDerivAt.comp a dmi
  have dr₀ := (ContinuousLinearMap.apply ℂ E (i v)).hasFDerivAt.comp a dmj
  have dl := dl₀.congr_of_eventuallyEq le
  have dr := dr₀.congr_of_eventuallyEq re
  have el := ((atVec u).hasFDerivAt.comp a (slotDiff h).hasFDerivAt).unique dl
  have er := ((atVec v).hasFDerivAt.comp a
    (slotDiff (swapSmooth h)).hasFDerivAt).unique dr
  calc
    fderiv ℂ R a u v = fderiv ℂ (fderiv ℂ m) (a,a) (j u) (i v) :=
      DFunLike.congr_fun er u
    _ = fderiv ℂ (fderiv ℂ m) (a,a) (i v) (j u) :=
      h.isSymmSndFDerivAt (by simp <;> decide) (j u) (i v)
    _ = fderiv ℂ L a v u := (DFunLike.congr_fun el v).symm

end Mixed

/-- The two Lie brackets in the differential and local integration theorems agree. -/
theorem frameBracket_eq_adjointBracket (E G : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace E G]
    [LieGroup 𝓘(ℂ,E) ∞ G] (u v : E) :
    leftBracket (chartAt E (1 : G)) u v = tangentBracket ℂ E G u v := by
  let e := chartAt E (1 : G)
  let a := e 1
  let m := fun p : E × E => e (e.symm p.1 * e.symm p.2)
  let c := fun p : E × E => e (e.symm p.1 * e.symm p.2 * (e.symm p.1)⁻¹)
  let L := slot m a
  let R := slot (fun p : E × E => m (p.2,p.1)) a
  let T := slot c a
  have he : (1 : G) ∈ e.source := mem_chart_source E _
  have ea : e.symm a = 1 := e.left_inv he
  have et : a ∈ e.target := e.map_source he
  have f : ContMDiff ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) ∞
      (fun p : G × G => p.1) := contMDiff_fst
  have s : ContMDiff ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) ∞
      (fun p : G × G => p.2) := contMDiff_snd
  have hm : ContDiffAt ℂ ∞ m (a,a) :=
    pairCoordinates ℂ E (fun p : G × G => p.1 * p.2) (f.mul s) 1 1 1 (one_mul _)
  have hc : ContDiffAt ℂ ∞ c (a,a) :=
    pairCoordinates ℂ E (fun p : G × G => p.1 * p.2 * p.1⁻¹)
      ((f.mul s).mul f.inv) 1 1 1 (by simp)
  have hi : HasFDerivAt (fun x : E => x) (ContinuousLinearMap.id ℂ E) a :=
    hasFDerivAt_id a
  have ri : R a = ContinuousLinearMap.id ℂ E := by
    have d : HasFDerivAt (fun y => m (y,a)) (ContinuousLinearMap.id ℂ E) a := by
      refine hi.congr_of_eventuallyEq ?_
      filter_upwards [e.open_target.mem_nhds et] with y hy
      change e (e.symm y * e.symm a) = y
      rw [ea,mul_one,e.right_inv hy]
    exact d.fderiv
  have ti : T a = ContinuousLinearMap.id ℂ E := by
    have d : HasFDerivAt (fun y => c (a,y)) (ContinuousLinearMap.id ℂ E) a := by
      refine hi.congr_of_eventuallyEq ?_
      filter_upwards [e.open_target.mem_nhds et] with y hy
      change e (e.symm a * e.symm y * (e.symm a)⁻¹) = y
      rw [ea,one_mul,inv_one,mul_one,e.right_inv hy]
    exact d.fderiv
  have fact : L =ᶠ[𝓝 a] (fun x => (R x).comp (T x)) := by
    have t : Continuous (fun x : E => (x,a)) := continuous_id.prodMk continuous_const
    filter_upwards [(t.tendsto a).eventually (diffSliceNear (swapSmooth hm)),
      (t.tendsto a).eventually (diffSliceNear hc)] with x hr ht
    have ca : c (x,a) = a := by
      change e (e.symm x * e.symm a * (e.symm x)⁻¹) = e 1
      rw [ea,mul_one,mul_inv_cancel]
    have dt : HasFDerivAt (fun y => c (x,y)) (T x) a := ht.hasFDerivAt
    have dr : HasFDerivAt (fun y => m (y,x)) (R x) (c (x,a)) := by
      rw [ca]
      exact hr.hasFDerivAt
    have dc : ContinuousAt (fun y => e.symm x * e.symm y * (e.symm x)⁻¹) a :=
      (continuousAt_const.mul (e.symm.continuousAt et)).mul continuousAt_const
    have cs : e.symm x * e.symm a * (e.symm x)⁻¹ ∈ e.source := by
      rw [ea,mul_one,mul_inv_cancel]
      exact he
    have d : HasFDerivAt (fun y => m (x,y)) ((R x).comp (T x)) a := by
      refine (dr.comp a dt).congr_of_eventuallyEq ?_
      filter_upwards [dc (e.open_source.mem_nhds cs)] with y hy
      change e (e.symm x * e.symm y) =
        e (e.symm (e (e.symm x * e.symm y * (e.symm x)⁻¹)) * e.symm x)
      rw [e.left_inv hy,mul_assoc (e.symm x * e.symm y),inv_mul_cancel,mul_one]
    exact d.fderiv
  have dl : DifferentiableAt ℂ L a := slotDiff hm
  have dr : DifferentiableAt ℂ R a := slotDiff (swapSmooth hm)
  have dt : DifferentiableAt ℂ T a := slotDiff hc
  have dv : HasFDerivAt (fun x => T x v) ((atVec v).comp (fderiv ℂ T a)) a :=
    (atVec v).hasFDerivAt.comp a dt.hasFDerivAt
  have fe : (fun x => L x v) =ᶠ[𝓝 a] (fun x => R x (T x v)) :=
    fact.mono fun _ hx => DFunLike.congr_fun hx v
  have d := (dr.hasFDerivAt.clm_apply dv).congr_of_eventuallyEq fe
  have eq := DFunLike.congr_fun (((atVec v).hasFDerivAt.comp a dl.hasFDerivAt).unique d) u
  simp only [Function.comp_apply,ri,ti] at eq
  have de : fderiv ℂ L a u v = fderiv ℂ T a u v + fderiv ℂ R a u v := by
    first
    | exact eq
    | rw [add_comm]
      exact eq
  have me : fderiv ℂ R a u v = fderiv ℂ L a v u := mixedSlots hm u v
  have te : T = adjointCoord ℂ E G := by
    first
    | rfl
    | have ce : c = fun p : E × E => e (e.symm p.1 * (e.symm p.2 * (e.symm p.1)⁻¹)) := by
        funext p
        exact congrArg e (mul_assoc _ _ _)
      change slot c a = _
      rw [ce] <;> rfl
  -- The vertical derivative agrees locally with the derivative of each slice.
  have df : HasFDerivAt (frame e) (fderiv ℂ L a) a := by
    refine dl.hasFDerivAt.congr_of_eventuallyEq ?_
    have t : Continuous (fun x : E => (x,a)) := continuous_id.prodMk continuous_const
    filter_upwards [(t.tendsto a).eventually (diffNear hm)] with x hx
    have dx : HasFDerivAt (fun _ : E => x) (0 : E →L[ℂ] E) a := by
      apply hasFDerivAt_const
    have ds : HasFDerivAt (fun y => m (x,y)) (frame e x) a :=
      hx.hasFDerivAt.comp a (dx.prodMk hi)
    exact ds.fderiv.symm
  change fderiv ℂ (frame e) a u v - fderiv ℂ (frame e) a v u =
    fderiv ℂ (adjointCoord ℂ E G) a u v
  rw [df.fderiv,← te,de,me,add_sub_cancel_right]

end ComplexFiberBundle.Algebra.LieGroups.CentralExtension

end
