import ComplexFiberBundle.Geometry.ParallelTransport.SmoothHorizontalTransport
import Mathlib.Tactic.Ring

/-!
Li–Sheng, Connections, metrics and Higgs fields on complex fiber bundles,
arXiv:2602.13838v3, §3.2, proof of Lemma 3.15, horizontal_ODE1.

The adapted chart is an arbitrary pair of local coordinates for the given
bundle. Its vertical differential identifies the given vertical complex
structure with multiplication by I. The library's real product charts are
used locally to compute the differential of the horizontal lift. The overlap
calculation permits a different product chart at every point.
-/

open Set Filter
open scoped Manifold ContDiff Topology BigOperators
open NzLean.HolomorphicConnections.RealBundleTransport
open NzLean.HolomorphicConnections.Definition310 (timeInterval)

namespace ComplexFiberBundle.Geometry.ParallelTransport

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

section Changes

variable {M : Type*} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E]

private theorem overlapGerm (e k d : OpenPartialHomeomorph M E) {x : M}
    (he : x ∈ e.source) (hk : x ∈ k.source) :
    (fun z => d (e.symm z)) =ᶠ[𝓝 (e x)]
      fun z => d (k.symm (k (e.symm z))) := by
  have hmem : e.symm (e x) ∈ k.source := by
    rw [e.left_inv he]
    exact hk
  have hnear : ∀ᶠ z in 𝓝 (e x), e.symm z ∈ k.source :=
    (e.symm.continuousAt (e.map_source he)).preimage_mem_nhds
      (k.open_source.mem_nhds hmem)
  filter_upwards [hnear] with z hz
  exact congrArg d (k.left_inv hz).symm

variable [NormedSpace ℝ E]

private theorem overlapDeriv (e k d : OpenPartialHomeomorph M E) {x : M}
    (he : x ∈ e.source) (hk : x ∈ k.source)
    (h : DifferentiableAt ℝ (fun z => k (e.symm z)) (e x))
    (g : DifferentiableAt ℝ (fun z => d (k.symm z)) (k x)) :
    DifferentiableAt ℝ (fun z => d (e.symm z)) (e x) ∧
    ∀ v : E, transitionD k d x (transitionD e k x v) = transitionD e d x v := by
  let φ : E → E := fun z => k (e.symm z)
  let ψ : E → E := fun z => d (k.symm z)
  have hφ : HasFDerivAt φ (transitionD e k x) (e x) := h.hasFDerivAt
  have hψ : HasFDerivAt ψ (transitionD k d x) (φ (e x)) := by
    have heq : φ (e x) = k x := congrArg k (e.left_inv he)
    rw [heq]
    exact g.hasFDerivAt
  have hcomp : HasFDerivAt (ψ ∘ φ)
      ((transitionD k d x).comp (transitionD e k x)) (e x) :=
    hψ.comp (e x) hφ
  have hgerm : (fun z => d (e.symm z)) =ᶠ[𝓝 (e x)] (ψ ∘ φ) :=
    overlapGerm e k d he hk
  have h'' : HasFDerivAt (fun z => d (e.symm z))
      ((transitionD k d x).comp (transitionD e k x)) (e x) :=
    hcomp.congr_of_eventuallyEq hgerm
  exact ⟨h''.differentiableAt,fun v =>
    congrArg (fun L : E →L[ℝ] E => L v) h''.fderiv.symm⟩

private theorem overlapSmooth (e k d : OpenPartialHomeomorph M E) {x : M}
    (he : x ∈ e.source) (hk : x ∈ k.source)
    (h : ContDiffAt ℝ ∞ (fun z => k (e.symm z)) (e x))
    (g : ContDiffAt ℝ ∞ (fun z => d (k.symm z)) (k x)) :
    ContDiffAt ℝ ∞ (fun z => d (e.symm z)) (e x) := by
  have g' : ContDiffAt ℝ ∞ (fun z => d (k.symm z)) (k (e.symm (e x))) := by
    rw [e.left_inv he]
    exact g
  have h' : ContDiffAt ℝ ∞ (fun z => d (k.symm (k (e.symm z)))) (e x) :=
    ContDiffAt.comp (f := fun z => k (e.symm z))
      (g := fun z => d (k.symm z)) (e x) g' h
  have hg := overlapGerm e k d he hk
  have h'' : ContDiffWithinAt ℝ ∞ (fun z => d (e.symm z)) univ (e x) := by
    refine h'.contDiffWithinAt.congr_of_eventuallyEq ?_ hg.self_of_nhds
    exact hg.filter_mono nhdsWithin_le_nhds
  exact h''

private theorem changeCurve (e d : OpenPartialHomeomorph M E)
    {c : ℝ → M} {J : Set ℝ} {t : ℝ} {v : E}
    (he : c t ∈ e.source) (hc : ContinuousWithinAt c J t)
    (hde : DifferentiableAt ℝ (fun z => d (e.symm z)) (e (c t)))
    (hd : HasDerivWithinAt (fun r => e (c r)) v J t) :
    HasDerivWithinAt (fun r => d (c r)) (transitionD e d (c t) v) J t := by
  let q : ℝ → E := fun r => e (c r)
  let ψ : E → E := fun z => d (e.symm z)
  have hq : HasDerivWithinAt q v J t := hd
  have hψ : HasFDerivAt ψ (transitionD e d (c t)) (q t) := hde.hasFDerivAt
  have h : HasDerivWithinAt (ψ ∘ q) (transitionD e d (c t) v) J t :=
    hψ.comp_hasDerivWithinAt t hq
  have hct : Tendsto c (𝓝[J] t) (𝓝 (c t)) := hc
  have hs : ∀ᶠ y in 𝓝 (c t), y ∈ e.source := e.open_source.mem_nhds he
  have hgerm : (fun r => d (c r)) =ᶠ[𝓝[J] t] (ψ ∘ q) := by
    filter_upwards [hct.eventually hs] with r hr
    exact congrArg d (e.left_inv hr).symm
  exact h.congr_of_eventuallyEq hgerm (congrArg d (e.left_inv he).symm)

end Changes

variable {n m : ℕ}

private theorem realCoordSmul (a : ℝ) (z : Coord m) :
    a • z = (a : ℂ) • z := by
  funext j
  exact Algebra.smul_def a (z j)

/-- Splitting the image of a complex multiple under a real-linear map
into its positive and conjugate columns. -/
private theorem splitAction (L : Coord n →L[ℝ] Coord m) (e : Coord n) (c : ℂ) :
    L (c • e) =
      c • ((2 : ℂ)⁻¹ • (L e - Complex.I • L (Complex.I • e))) +
      star c • ((2 : ℂ)⁻¹ • (L e + Complex.I • L (Complex.I • e))) := by
  have hc : c • e = c.re • e + c.im • (Complex.I • e) := by
    rw [realCoordSmul,realCoordSmul,smul_smul,← add_smul,Complex.re_add_im]
  have hr : (c.re : ℂ) = (c + star c) * (2 : ℂ)⁻¹ := by
    have h : (c.re : ℂ) * 2 = c + star c := by
      change (c.re : ℂ) * 2 = c + (starRingEnd ℂ) c
      rw [mul_two]
      apply Complex.ext <;> simp
    rw [← h]
    ring
  have hi : (c.im : ℂ) = ((star c - c) * Complex.I) * (2 : ℂ)⁻¹ := by
    have h : (c.im : ℂ) * 2 = (star c - c) * Complex.I := by
      change (c.im : ℂ) * 2 = ((starRingEnd ℂ) c - c) * Complex.I
      rw [mul_two]
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    rw [← h]
    ring
  rw [hc,map_add,map_smul,map_smul,realCoordSmul,realCoordSmul,hr,hi]
  funext j
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  ring

/-- The velocity convention is differentiation within the original unit
interval, including at its endpoints. -/
def baseChartVelocity {B : Type*} [TopologicalSpace B]
    (d : OpenPartialHomeomorph B (Coord n)) (γ : ℝ → B) (t : ℝ) : Coord n :=
  derivWithin (fun r => d (γ r)) timeInterval t

universe u

variable {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S}

/-- An adapted coordinate pair (s,z). The base coordinate is compatible
with the complex atlas. The total coordinate and its inverse are smooth
in the real atlas, the first coordinate is the projection, and the vertical
coordinate intertwines the given J with multiplication by I.

The source is an arbitrary open chart domain. In particular it need not
be contained in the source of any single bundle trivialization. -/
structure AdaptedBundleChart (P : ComplexBundle n m Y f) where
  base : OpenPartialHomeomorph S (Coord n)
  total : OpenPartialHomeomorph X (TotalModel n m)
  base_source : ∀ x ∈ total.source, f x ∈ base.source
  projection : ∀ x ∈ total.source, (total x).1 = base (f x)
  base_changes : ∀ (s y : S), y ∈ base.source →
    y ∈ (chartAt (Coord n) s).source →
    DifferentiableAt ℂ (fun z => chartAt (Coord n) s (base.symm z)) (base y) ∧
    DifferentiableAt ℂ (fun z => base ((chartAt (Coord n) s).symm z))
      (chartAt (Coord n) s y)
  smooth_coordinates : ∀ x ∈ total.source,
    ContDiffAt ℝ ∞ (fun z => total ((chartAt (TotalModel n m) x).symm z))
      (chartAt (TotalModel n m) x x) ∧
    ContDiffAt ℝ ∞ (fun z => chartAt (TotalModel n m) x (total.symm z))
      (total x)
  vertical_complex : ∀ (i : S × Y) (x : X), x ∈ (P.chart i).source →
    x ∈ total.source → ∀ a : Coord m,
      let T := transitionD (P.chart i) total x
      T (0,P.J i (P.chart i x) a) = (0,Complex.I • (T (0,a)).2)

private def auxiliaryIndex (P : ComplexBundle n m Y f) (x : X) : S × Y :=
  (f x,(P.triv (f x) x).2)

private theorem auxiliaryIndex_mem (P : ComplexBundle n m Y f) (x : X) :
    x ∈ (P.chart (auxiliaryIndex P x)).source := by
  apply (P.chart_source (auxiliaryIndex P x) x).mpr
  exact ⟨P.mem_patch (f x),mem_chart_source (Coord m) (P.triv (f x) x).2⟩

variable {P : ComplexBundle n m Y f}

/-- Inverse coordinates on a fixed base slice land in the actual fiber. -/
theorem AdaptedBundleChart.sliceFiber (K : AdaptedBundleChart P)
    {s : S} (hs : s ∈ K.base.source) {v : Coord m}
    (hv : (K.base s,v) ∈ K.total.target) :
    f (K.total.symm (K.base s,v)) = s := by
  have hin := K.total.map_target hv
  have hb := K.base_source _ hin
  have he : K.base (f (K.total.symm (K.base s,v))) = K.base s :=
    (K.projection _ hin).symm.trans (congrArg Prod.fst (K.total.right_inv hv))
  exact (K.base.left_inv hb).symm.trans
    ((congrArg K.base.symm he).trans (K.base.left_inv hs))

private theorem adaptedChanges (K : AdaptedBundleChart P) (i : S × Y)
    (x : X) (hx : x ∈ K.total.source) (hi : x ∈ (P.chart i).source) :
    ContDiffAt ℝ ∞ (fun z => K.total ((P.chart i).symm z)) (P.chart i x) ∧
    ContDiffAt ℝ ∞ (fun z => P.chart i (K.total.symm z)) (K.total x) := by
  let d := chartAt (TotalModel n m) x
  have hd : x ∈ d.source := mem_chart_source _ _
  have h₁ := P.smooth_coordinates i x hi
  have h₂ := K.smooth_coordinates x hx
  exact ⟨overlapSmooth (P.chart i) d K.total hi hd h₁.2 h₂.1,
    overlapSmooth K.total d (P.chart i) hx hd h₂.2 h₁.1⟩

/-- The vertical component of the actual real horizontal lift in the given
adapted chart. The inner differential changes base velocities, and the outer
differential changes the entire lifted vector, including its base component. -/
def verticalLiftInChart (A : OneZeroConnection P) (K : AdaptedBundleChart P)
    (w : TotalModel n m) : Coord n →L[ℝ] Coord m :=
  let x := K.total.symm w
  let i := auxiliaryIndex P x
  (ContinuousLinearMap.snd ℝ (Coord n) (Coord m)).comp
    ((transitionD (P.chart i) K.total x).comp
      ((A.toReal.lift i (P.chart i x)).comp
        (transitionD K.base (chartAt (Coord n) i.1) (f x))))

/-- Any bundle chart containing the point computes the same lift. This is
also the local formula needed to differentiate the pointwise definition. -/
theorem verticalLiftInChart_apply (A : OneZeroConnection P) (K : AdaptedBundleChart P)
    (x : X) (hx : x ∈ K.total.source) (i : S × Y)
    (hi : x ∈ (P.chart i).source) (v : Coord n) :
    verticalLiftInChart A K (K.total x) v =
      (transitionD (P.chart i) K.total x
        (A.toReal.lift i (P.chart i x)
          (transitionD K.base (chartAt (Coord n) i.1) (f x) v))).2 := by
  let j := auxiliaryIndex P x
  have hj : x ∈ (P.chart j).source := auxiliaryIndex_mem P x
  let bi := chartAt (Coord n) i.1
  let bj := chartAt (Coord n) j.1
  have hbi : f x ∈ bi.source := P.patch_in i.1 ((P.chart_source i x).mp hi).1
  have hbj : f x ∈ bj.source := P.patch_in j.1 ((P.chart_source j x).mp hj).1
  have hs := K.base_source x hx
  have di := K.base_changes i.1 (f x) hs hbi
  have dj := K.base_changes j.1 (f x) hs hbj
  have dij := (overlapDeriv bi K.base bj hbi hs
    (di.2.restrictScalars ℝ) (dj.1.restrictScalars ℝ)).1
  have hbase := (overlapDeriv K.base bi bj hs hbi
    (di.1.restrictScalars ℝ) dij).2 v
  have hcomp := A.toReal.compatible i j x hi hj (transitionD K.base bi (f x) v)
  have heq := (congrArg (A.toReal.lift j (P.chart j x)) hbase.symm).trans hcomp
  let d := chartAt (TotalModel n m) x
  have hd : x ∈ d.source := mem_chart_source _ _
  have hij := (overlapDeriv (P.chart i) d (P.chart j) hi hd
    ((P.smooth_coordinates i x hi).2.differentiableAt (by simp))
    ((P.smooth_coordinates j x hj).1.differentiableAt (by simp))).1
  have htotal := (overlapDeriv (P.chart i) (P.chart j) K.total hi hj hij
    ((adaptedChanges K j x hx hj).1.differentiableAt (by simp))).2
  have hfinal := (congrArg (transitionD (P.chart j) K.total x) heq).trans
    (htotal (A.toReal.lift i (P.chart i x) (transitionD K.base bi (f x) v)))
  unfold verticalLiftInChart
  rw [K.total.left_inv hx]
  exact congrArg Prod.snd hfinal

/-- The positive column Γ_j in the adapted coordinates. Complex linear
projection of the real lift gives the coefficient of the base velocity. -/
def horizontalA (A : OneZeroConnection P) (K : AdaptedBundleChart P)
    (w : TotalModel n m) (j : Fin n) : Coord m :=
  let L := verticalLiftInChart A K w
  let e := (Pi.single j (1 : ℂ) : Coord n)
  (2 : ℂ)⁻¹ • (L e - Complex.I • L (Complex.I • e))

/-- The conjugate-velocity column, the conjugate of Γ_j with barred
vertical index, obtained from the conjugate-linear part of the real lift. -/
def horizontalB (A : OneZeroConnection P) (K : AdaptedBundleChart P)
    (w : TotalModel n m) (j : Fin n) : Coord m :=
  let L := verticalLiftInChart A K w
  let e := (Pi.single j (1 : ℂ) : Coord n)
  (2 : ℂ)⁻¹ • (L e + Complex.I • L (Complex.I • e))

/-- The two sums in the paper's horizontal ODE, in the supplied chart. -/
def horizontalField (A : OneZeroConnection P) (K : AdaptedBundleChart P)
    (γ : ℝ → S) (t : ℝ) (z : Coord m) : Coord m :=
  let v := baseChartVelocity K.base γ t
  let w := (K.base (γ t),z)
  ∑ j : Fin n, (v j • horizontalA A K w j + star (v j) • horizontalB A K w j)

theorem horizontalField_eq (A : OneZeroConnection P) (K : AdaptedBundleChart P)
    (γ : ℝ → S) (t : ℝ) (z : Coord m) :
    horizontalField A K γ t z =
      verticalLiftInChart A K (K.base (γ t),z) (baseChartVelocity K.base γ t) := by
  let v := baseChartVelocity K.base γ t
  let L := verticalLiftInChart A K (K.base (γ t),z)
  have h : (∑ j : Fin n, v j • (Pi.single j (1 : ℂ) : Coord n)) = v := by
    funext k
    rw [Finset.sum_apply,Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  symm
  calc
    L v = L (∑ j : Fin n, v j • (Pi.single j (1 : ℂ) : Coord n)) :=
      congrArg L h.symm
    _ = horizontalField A K γ t z := by
      rw [map_sum]
      unfold horizontalField
      refine Finset.sum_congr rfl ?_
      intro j _
      exact splitAction L (Pi.single j 1) (v j)

/-- Along a base slice the base change differential is fixed. On a
neighborhood in the slice, a single auxiliary chart computes the lift,
so the varying total differential is the derivative of a smooth transition. -/
private theorem differentiableLiftSlice (A : OneZeroConnection P)
    (K : AdaptedBundleChart P) (x : X) (hx : x ∈ K.total.source) (v : Coord n) :
    DifferentiableAt ℝ (fun y => verticalLiftInChart A K (K.base (f x),y) v)
      (K.total x).2 := by
  let i := auxiliaryIndex P x
  have hi : x ∈ (P.chart i).source := auxiliaryIndex_mem P x
  let u := (K.total x).2
  let w : Coord m → TotalModel n m := fun y => (K.base (f x),y)
  have hw : ContDiff ℝ ∞ w := contDiff_const.prodMk contDiff_id
  have hw0 : w u = K.total x := Prod.ext (K.projection x hx).symm rfl
  let q : Coord m → TotalModel n m := fun y => P.chart i (K.total.symm (w y))
  have hq0 : q u = P.chart i x := by
    change P.chart i (K.total.symm (w u)) = _
    rw [hw0,K.total.left_inv hx]
  have hchange := adaptedChanges K i x hx hi
  have hback : ContDiffAt ℝ ∞ (fun z => P.chart i (K.total.symm z)) (w u) := by
    rw [hw0]
    exact hchange.2
  have hq : ContDiffAt ℝ ∞ q u :=
    ContDiffAt.comp (f := w) (g := fun z => P.chart i (K.total.symm z))
      u hback hw.contDiffAt
  have dq := hq.differentiableAt (by simp)
  let R : TotalModel n m → TotalModel n m := fun z => K.total ((P.chart i).symm z)
  have hR : ContDiffAt ℝ ∞ R (q u) := by
    rw [hq0]
    exact hchange.1
  let D : Coord m → TotalModel n m →L[ℝ] TotalModel n m :=
    fun y => fderiv ℝ R (q y)
  have hD : DifferentiableAt ℝ D u :=
    DifferentiableAt.comp (f := q) (g := fderiv ℝ R) u
      ((hR.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero) dq
  have hM : ContDiffAt ℝ ∞ (A.coeff i) (q u) := by
    rw [hq0]
    exact A.smooth i x hi
  have hMf : DifferentiableAt ℝ (fun y => A.coeff i (q y)) u :=
    DifferentiableAt.comp (f := q) (g := A.coeff i) u
      (hM.differentiableAt (by simp)) dq
  let a := transitionD K.base (chartAt (Coord n) i.1) (f x) v
  let ev := (ContinuousLinearMap.apply ℂ (TotalModel n m)
    (velocityPair n a)).restrictScalars ℝ
  let V : Coord m → TotalModel n m := fun y => A.coeff i (q y) (velocityPair n a)
  have hV : DifferentiableAt ℝ V u :=
    (ev.hasFDerivAt.comp u hMf.hasFDerivAt).differentiableAt
  have hfull : DifferentiableAt ℝ (fun y => D y (V y)) u := hD.clm_apply hV
  have hd : DifferentiableAt ℝ (fun y => (D y (V y)).2) u :=
    ((ContinuousLinearMap.snd ℝ (Coord n) (Coord m)).hasFDerivAt.comp u
      hfull.hasFDerivAt).differentiableAt
  have ht : w u ∈ K.total.target := by
    rw [hw0]
    exact K.total.map_source hx
  have hm : K.total.symm (w u) ∈ (P.chart i).source := by
    rw [hw0,K.total.left_inv hx]
    exact hi
  have hwc : ContinuousAt w u := hw.continuous.continuousAt
  have hsc : ContinuousAt (fun y => K.total.symm (w y)) u :=
    ContinuousAt.comp (f := w) (g := K.total.symm)
      (K.total.symm.continuousAt ht) hwc
  have h₁ : ∀ᶠ y in 𝓝 u, w y ∈ K.total.target :=
    hwc.preimage_mem_nhds (K.total.open_target.mem_nhds ht)
  have h₂ : ∀ᶠ y in 𝓝 u, K.total.symm (w y) ∈ (P.chart i).source :=
    hsc.preimage_mem_nhds ((P.chart i).open_source.mem_nhds hm)
  have hg : (fun y => verticalLiftInChart A K (K.base (f x),y) v) =ᶠ[𝓝 u]
      fun y => (D y (V y)).2 := by
    filter_upwards [h₁,h₂] with y hy hyi
    have hfy : f (K.total.symm (w y)) = f x :=
      K.sliceFiber (K.base_source x hx) (v := y) hy
    have he := verticalLiftInChart_apply A K (K.total.symm (w y))
      (K.total.map_target hy) i hyi v
    rw [K.total.right_inv hy,hfy] at he
    exact he
  exact (hd.hasFDerivAt.congr_of_eventuallyEq hg).differentiableAt

/-- Transform the library's horizontal equation to the supplied adapted
chart. Projecting the transformed tangent gives the base velocity and the
fiber equation. The real chain rule is taken within the unit interval. -/
theorem adaptedChartEquation (A : OneZeroConnection P) (K : AdaptedBundleChart P)
    {γ : ℝ → S} {c : ℝ → X} {t : ℝ} (hγ : SmoothBundlePath n γ)
    (hc : IsHorizontalOn A γ timeInterval c) (ht : t ∈ timeInterval)
    (hx : c t ∈ K.total.source) :
    (K.total (c t)).1 = K.base (γ t) ∧
    HasDerivWithinAt (fun r => K.base (γ r))
      (baseChartVelocity K.base γ t) timeInterval t ∧
    DifferentiableAt ℝ (horizontalField A K γ t) (K.total (c t)).2 ∧
    HasDerivWithinAt (fun r => (K.total (c r)).2)
      (horizontalField A K γ t (K.total (c t)).2) timeInterval t := by
  have hp : f (c t) = γ t := (hc.2 t ht).1
  have hf : (K.total (c t)).1 = K.base (γ t) :=
    (K.projection (c t) hx).trans (congrArg K.base hp)
  let i := auxiliaryIndex P (c t)
  have hi : c t ∈ (P.chart i).source := auxiliaryIndex_mem P (c t)
  let bi := chartAt (Coord n) i.1
  let v := baseChartVelocity bi γ t
  let w := transitionD (P.chart i) K.total (c t)
    (A.toReal.lift i (P.chart i (c t)) v)
  have hreal := (horizontal_iff A γ timeInterval c).mp hc
  have dp : HasDerivWithinAt (fun r => P.chart i (c r))
      (A.toReal.lift i (P.chart i (c t)) v) timeInterval t :=
    (hreal.2 t ht).2 i hi
  have dk : HasDerivWithinAt (fun r => K.total (c r)) w timeInterval t :=
    changeCurve (P.chart i) K.total (c := c) (t := t) hi (hc.1 t ht)
      ((adaptedChanges K i (c t) hx hi).1.differentiableAt (by simp)) dp
  have df : HasDerivWithinAt (fun r => (K.total (c r)).1) w.1 timeInterval t :=
    (ContinuousLinearMap.fst ℝ (Coord n) (Coord m)).hasFDerivAt.comp_hasDerivWithinAt t dk
  have db : HasDerivWithinAt (fun r => K.base (γ r)) w.1 timeInterval t := by
    have hct : Tendsto c (𝓝[timeInterval] t) (𝓝 (c t)) := hc.1 t ht
    have hs : ∀ᶠ y in 𝓝 (c t), y ∈ K.total.source :=
      K.total.open_source.mem_nhds hx
    refine df.congr_of_eventuallyEq ?_ hf.symm
    filter_upwards [hct.eventually hs,self_mem_nhdsWithin] with r hr hr'
    exact ((K.projection (c r) hr).trans (congrArg K.base (hc.2 r hr').1)).symm
  have hu : UniqueDiffWithinAt ℝ timeInterval t := uniqueDiffOn_Icc zero_lt_one t ht
  have ds : HasDerivWithinAt (fun r => K.base (γ r))
      (baseChartVelocity K.base γ t) timeInterval t := by
    unfold baseChartVelocity
    rw [db.derivWithin hu]
    exact db
  have hb : γ t ∈ K.base.source := by
    rw [← hp]
    exact K.base_source (c t) hx
  have hbi : γ t ∈ bi.source := by
    rw [← hp]
    exact P.patch_in i.1 ((P.chart_source i _).mp hi).1
  have de := changeCurve K.base bi (c := γ) (t := t) hb (hγ.1 t ht)
    ((K.base_changes i.1 (γ t) hb hbi).1.restrictScalars ℝ) ds
  have toOld : transitionD K.base bi (f (c t)) (baseChartVelocity K.base γ t) = v := by
    rw [hp]
    exact (de.derivWithin hu).symm
  have hpair : K.total (c t) = (K.base (γ t),(K.total (c t)).2) := Prod.ext hf rfl
  have rhs : horizontalField A K γ t (K.total (c t)).2 = w.2 := by
    have h := verticalLiftInChart_apply A K (c t) hx i hi (baseChartVelocity K.base γ t)
    rw [toOld] at h
    rw [horizontalField_eq,← hpair]
    exact h
  refine ⟨hf,ds,?_,?_⟩
  · have h := differentiableLiftSlice A K (c t) hx (baseChartVelocity K.base γ t)
    rw [hp] at h
    have he : horizontalField A K γ t = fun z =>
        verticalLiftInChart A K (K.base (γ t),z) (baseChartVelocity K.base γ t) :=
      funext (horizontalField_eq A K γ t)
    rw [he]
    exact h
  · rw [rhs]
    exact (ContinuousLinearMap.snd ℝ (Coord n) (Coord m)).hasFDerivAt.comp_hasDerivWithinAt t dk

end

end ComplexFiberBundle.Geometry.ParallelTransport
