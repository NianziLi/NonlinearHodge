import ComplexFiberBundle.Geometry.Energy.TangentSymplecticConnection
import ComplexFiberBundle.Geometry.HolomorphicConnections.ComplexConnections
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

noncomputable section

open Filter Set
open scoped Manifold Topology ContDiff BigOperators

namespace ComplexFiberBundle.Geometry.KahlerFibrations

open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections
open NonlinearHodge.PaperGeometry.RelativeSymplectic

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

/-
Li–Sheng, arXiv:2602.13838v3, §4, Example 4.16, near source line 1650.
This is the smooth coefficient step preceding the mixed bracket calculation.
We use the native holomorphic tangent sequence and the conjugate scalar
arithmetic of ComplexConnections. Local inversion is proved by elimination
in a frame matrix normalized at the center of a chart. Thus smoothness of
the pointwise dual frame is not assumed.
-/

section FiniteSystems

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

private theorem realLinearSmoothAt {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {p : D} {u : D → Y} (L : Y →ₗ[ℝ] ℂ)
    (hu : ContDiffAt ℝ ∞ u p) :
    ContDiffAt ℝ ∞ (fun z => L (u z)) p := by
  let T : Y →L[ℝ] ℂ := ⟨L, L.continuous_of_finiteDimensional⟩
  have ht : ContDiffAt ℝ ∞ T (u p) := T.contDiff.contDiffAt
  exact ht.comp p hu

private theorem conjugateSmoothAt {p : D} {u : D → ℂ}
    (hu : ContDiffAt ℝ ∞ u p) :
    ContDiffAt ℝ ∞ (fun z => starRingEnd ℂ (u z)) p := by
  let L : ℂ →ₗ[ℝ] ℂ :=
    { toFun := starRingEnd ℂ
      map_add' := fun z w => map_add (starRingEnd ℂ) z w
      map_smul' := by
        intro r z
        change starRingEnd ℂ (r • z) = r • starRingEnd ℂ z
        simp only [starRingEnd_apply, star_smul, star_trivial] }
  let T : ℂ →L[ℝ] ℂ :=
    ⟨L, show Continuous (star : ℂ → ℂ) from continuous_star⟩
  have ht : ContDiffAt ℝ ∞ T (u p) := T.contDiff.contDiffAt
  exact ht.comp p hu

variable {ι : Type*} [DecidableEq ι]

private theorem smoothSumAt (p : D) (s : Finset ι) (f : ι → D → ℂ)
    (h : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) p) :
    ContDiffAt ℝ ∞ (fun z => ∑ i ∈ s, f i z) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      apply contDiffAt_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih (fun i hi => h i (Finset.mem_insert.mpr (Or.inr hi))))

/-- Smooth inversion at a point where the coefficient matrix is the identity.
The row operations use multiplication and subtraction before the final
division by a pivot which is nonzero near the center. -/
private theorem smoothLinearSystemAt (p : D) (c : D → ι → ℂ)
    (s : Finset ι) (M : D → ι → ι → ℂ)
    (hM : ∀ i j, ContDiffAt ℝ ∞ (fun z => M z i j) p)
    (hI : ∀ i ∈ s, ∀ j ∈ s, M p i j = if i = j then 1 else 0)
    (hR : ∀ i ∈ s, ContDiffAt ℝ ∞
      (fun z => ∑ j ∈ s, M z i j * c z j) p) :
    ∀ i ∈ s, ContDiffAt ℝ ∞ (fun z => c z i) p := by
  induction s using Finset.induction_on generalizing M with
  | empty => simp
  | insert a s ha ih =>
      have haa : a ∈ insert a s := Finset.mem_insert_self _ _
      have hs (i : ι) (hi : i ∈ s) : i ∈ insert a s :=
        Finset.mem_insert.mpr (Or.inr hi)
      let N (z : D) (i j : ι) :=
        M z a a * M z i j - M z i a * M z a j
      have hN (i j : ι) : ContDiffAt ℝ ∞ (fun z => N z i j) p :=
        ((hM a a).mul (hM i j)).sub ((hM i a).mul (hM a j))
      have hNI (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
          N p i j = if i = j then 1 else 0 := by
        have hia : i ≠ a := by
          intro e
          exact ha (e ▸ hi)
        dsimp only [N]
        rw [hI a haa a haa, hI i (hs i hi) j (hs j hj),
          hI i (hs i hi) a haa, if_pos rfl, if_neg hia,
          one_mul, zero_mul, sub_zero]
      have hNR (i : ι) (hi : i ∈ s) : ContDiffAt ℝ ∞
          (fun z => ∑ j ∈ s, N z i j * c z j) p := by
        have e : (fun z => ∑ j ∈ s, N z i j * c z j) =
            (fun z => M z a a * (∑ j ∈ insert a s, M z i j * c z j) -
              M z i a * (∑ j ∈ insert a s, M z a j * c z j)) := by
          funext z
          calc
            _ = M z a a * (∑ j ∈ s, M z i j * c z j) -
                M z i a * (∑ j ∈ s, M z a j * c z j) := by
                  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl ?_
                  intro j _
                  simp only [N, sub_mul, mul_assoc]
            _ = _ := by
                  simp only [Finset.sum_insert ha]
                  ring
        rw [e]
        exact ((hM a a).mul (hR i (hs i hi))).sub
          ((hM i a).mul (hR a haa))
      have lower := ih N hN hNI hNR
      have rest : ContDiffAt ℝ ∞
          (fun z => ∑ j ∈ s, M z a j * c z j) p :=
        smoothSumAt p s (fun j z => M z a j * c z j)
          (fun j hj => (hM a j).mul (lower j hj))
      have pivot : ContDiffAt ℝ ∞ (fun z => M z a a * c z a) p := by
        simpa only [Finset.sum_insert ha, add_sub_cancel_right] using
          (hR a haa).sub rest
      have hn : M p a a ≠ 0 := by
        rw [hI a haa a haa, if_pos rfl]
        exact one_ne_zero
      intro i hi
      rcases Finset.mem_insert.mp hi with e | hi'
      · subst i
        have he : (fun z => c z a) =ᶠ[𝓝 p]
            (fun z => (M z a a * c z a) / M z a a) := by
          filter_upwards [(hM a a).continuousAt.eventually_ne hn] with z hz
          exact (eq_div_iff hz).mpr (mul_comm _ _)
        have invC : ContDiffAt ℂ ∞ (fun t : ℂ => t⁻¹) (M p a a) := by
          have h1 : ContDiffAt ℂ ∞ (fun _ : ℂ => (1 : ℂ)) (M p a a) :=
            contDiffAt_const
          have hid : ContDiffAt ℂ ∞ (fun t : ℂ => t) (M p a a) :=
            contDiffAt_id
          have hdiv : ContDiffAt ℂ ∞ (fun t : ℂ => (1 : ℂ) / t) (M p a a) :=
            h1.div hid hn
          simpa only [one_div] using hdiv
        have invR : ContDiffAt ℝ ∞ (fun t : ℂ => t⁻¹) (M p a a) :=
          invC.restrict_scalars ℝ
        have hinv : ContDiffAt ℝ ∞ (fun z => (M z a a)⁻¹) p :=
          invR.comp p (hM a a)
        simp only [div_eq_mul_inv] at he
        exact (pivot.mul hinv).congr_of_eventuallyEq he
      · exact lower i hi'

end FiniteSystems

section Charts

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]

/-- Tangent coordinates in the chart centered at x, starting from the
preferred tangent coordinates at y used by the native tangent sequence. -/
def tangentChartLinear (x y : X) : E →L[ℂ] E :=
  fderiv ℂ ((chartAt E x) ∘ (chartAt E y).symm) (chartAt E y y)

private theorem tangentChartLinear_self (x : X) (v : E) :
    tangentChartLinear (E := E) x x v = v := by
  have h : (chartAt E x) ∘ (chartAt E x).symm =ᶠ[𝓝 (chartAt E x x)]
      (id : E → E) := by
    filter_upwards [(chartAt E x).open_target.mem_nhds
      ((chartAt E x).map_source (mem_chart_source E x))] with z hz
    exact (chartAt E x).right_inv hz
  unfold tangentChartLinear
  rw [h.fderiv_eq, fderiv_id] <;> rfl

variable [NormedSpace ℝ E]

/-- Real smoothness of a section of the holomorphic tangent bundle,
tested in the usual tangent trivializations. Values off U are immaterial. -/
def SmoothOneZeroOn (U : Set X) (v : X → E) : Prop :=
  ∀ x ∈ U, ContDiffAt ℝ ∞
    (fun z : E => tangentChartLinear (E := E) x ((chartAt E x).symm z)
      (v ((chartAt E x).symm z))) (chartAt E x x)

/-- The real two-form is smooth, closed and of type (1,1). The coordinate
representatives are required to represent the given form on the chart,
and closedness uses the exterior derivative of RelativeSymplectic. -/
def SmoothClosedOneOneInCharts (formX : X → Form E) : Prop :=
  (∀ (x : X) (u v : E), formX x (Complex.I • u) (Complex.I • v) = formX x u v) ∧
  (∀ (x : X) (u v : E), formX x u v = -(formX x v u)) ∧
  ∀ x : X, ∃ Ω : E → Form E,
    (∀ y ∈ (chartAt E x).source, ∀ u v : E,
      Ω (chartAt E x y) (tangentChartLinear (E := E) x y u)
        (tangentChartLinear (E := E) x y v) = formX y u v) ∧
    ContDiffAt ℝ ∞ Ω (chartAt E x x) ∧
    ∀ u v w : E, exterior Ω (chartAt E x x) u v w = 0

end Charts

/-- A smooth complex function on the open set U. The extension is only
required to be smooth at points of U. Using the subtype gives actual
uniqueness of functions on U. -/
def SmoothFrameScalar (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    (U : Set X) (f : U → ℂ) : Prop :=
  ∃ g : X → ℂ, (∀ x : U, g x.1 = f x) ∧
    ∀ x ∈ U, ContDiffAt ℝ ∞ (fun z : E => g ((chartAt E x).symm z))
      (chartAt E x x)

private theorem expandInSpan {ι P : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup P] [Module ℂ P]
    (v : ι → P) (θ : ι → P →ₗ[ℂ] ℂ)
    (hd : ∀ i j, θ i (v j) = if i = j then 1 else 0)
    (w : P) (hw : w ∈ Submodule.span ℂ (Set.range v)) :
    w = ∑ i, θ i w • v i := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      rw [Finset.sum_eq_single j]
      · rw [hd j j, if_pos rfl, one_smul]
      · intro i _ hij
        rw [hd i j, if_neg hij, zero_smul]
      · intro hn
        exact (hn (Finset.mem_univ j)).elim
  | zero => simp
  | add u w _ _ hu hw =>
      simp only [map_add, add_smul, Finset.sum_add_distrib]
      exact congrArg₂ (fun a b : P => a + b) hu hw
  | smul c u _ hu =>
      calc
        c • u = c • (∑ i, θ i u • v i) :=
          congrArg (fun z : P => c • z) hu
        _ = _ := by
          simp only [Finset.smul_sum, map_smul, smul_eq_mul, mul_smul]

section Frames

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [ChartedSpace E X]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Freeze the dual covectors at x. In tangent coordinates the moving
frame then has coefficient matrix equal to the identity at the center.
An expansion on U determines a smooth solution of this local system. -/
private theorem smoothFrameCoordinates {U : Set X} (hU : IsOpen U)
    (v : ι → X → E) (θ : X → ι → E →ₗ[ℂ] ℂ)
    (hv : ∀ i, SmoothOneZeroOn U (v i))
    (hd : ∀ x ∈ U, ∀ i j, θ x i (v j x) = if i = j then 1 else 0)
    (w : X → E) (hw : SmoothOneZeroOn U w) (c : ι → X → ℂ)
    (he : ∀ y ∈ U, w y = ∑ i, c i y • v i y)
    (x : X) (hx : x ∈ U) (i : ι) :
    ContDiffAt ℝ ∞ (fun z : E => c i ((chartAt E x).symm z))
      (chartAt E x x) := by
  let φ := chartAt E x
  let p := φ x
  let y : E → X := φ.symm
  let T (z : E) := tangentChartLinear (E := E) x (y z)
  let M (z : E) (j k : ι) := θ x j (T z (v k (y z)))
  let d (z : E) (k : ι) := c k (y z)
  have h0 : y p = x := φ.left_inv (mem_chart_source E x)
  have hp : ∀ᶠ z in 𝓝 p, y z ∈ U := by
    have hcont : ContinuousAt y p :=
      φ.symm.continuousAt (φ.map_source (mem_chart_source E x))
    have hy : y p ∈ U := by
      rw [h0]
      exact hx
    exact hcont (hU.mem_nhds hy)
  refine smoothLinearSystemAt p d Finset.univ M ?_ ?_ ?_ i (Finset.mem_univ i)
  · intro j k
    exact realLinearSmoothAt ((θ x j).restrictScalars ℝ) (hv k x hx)
  · intro j _ k _
    change θ x j (tangentChartLinear (E := E) x (y p) (v k (y p))) = _
    rw [h0, tangentChartLinear_self, hd x hx]
  · intro j _
    have hw' : ContDiffAt ℝ ∞ (fun z => θ x j (T z (w (y z)))) p :=
      realLinearSmoothAt ((θ x j).restrictScalars ℝ) (hw x hx)
    have e : (fun z => ∑ k, M z j k * d z k) =ᶠ[𝓝 p]
        (fun z => θ x j (T z (w (y z)))) := by
      filter_upwards [hp] with z hz
      symm
      calc
        θ x j (T z (w (y z))) = θ x j (T z (∑ k, d z k • v k (y z))) :=
          congrArg (fun t : E => θ x j (T z t)) (he (y z) hz)
        _ = ∑ k, M z j k * d z k := by
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [map_smul, map_smul, smul_eq_mul]
          exact mul_comm _ _
    exact hw'.congr_of_eventuallyEq e

/-- The same frame calculation gives the original and conjugate
expansions. The duality identities give uniqueness on overlaps. -/
private theorem twoFrameExpansions {U : Set X} (hU : IsOpen U)
    (v : ι → X → E) (θ : X → ι → E →ₗ[ℂ] ℂ)
    (hv : ∀ i, SmoothOneZeroOn U (v i))
    (hd : ∀ x ∈ U, ∀ i j, θ x i (v j x) = if i = j then 1 else 0)
    (w : X → E) (hw : SmoothOneZeroOn U w)
    (hspan : ∀ x ∈ U, w x ∈ Submodule.span ℂ (Set.range (fun i => v i x))) :
    (∃! b : ι → U → ℂ, (∀ i, SmoothFrameScalar E U (b i)) ∧
      ∀ x : U, w x.1 = ∑ i, b i x • v i x.1) ∧
    (∃! a : ι → U → ℂ, (∀ i, SmoothFrameScalar E U (a i)) ∧
      ∀ x : U, toConj (w x.1) = ∑ i, a i x • toConj (v i x.1)) := by
  let c (i : ι) (x : X) := θ x i (w x)
  have he (x : X) (hx : x ∈ U) : w x = ∑ i, c i x • v i x :=
    expandInSpan (fun i => v i x) (θ x) (hd x hx) (w x) (hspan x hx)
  have hs := smoothFrameCoordinates hU v θ hv hd w hw c he
  have readCoeff (x : U) (b : ι → ℂ)
      (hb : w x.1 = ∑ j, b j • v j x.1) (i : ι) : c i x.1 = b i := by
    change θ x.1 i (w x.1) = b i
    rw [hb, map_sum, Finset.sum_eq_single i]
    · rw [map_smul, hd x.1 x.2 i i, if_pos rfl, smul_eq_mul, mul_one]
    · intro j _ hj
      rw [map_smul, hd x.1 x.2 i j, if_neg (Ne.symm hj), smul_zero]
    · intro hn
      exact (hn (Finset.mem_univ i)).elim
  constructor
  · refine ⟨fun i x => c i x.1, ⟨?_, ?_⟩, ?_⟩
    · intro i
      exact ⟨c i, fun _ => rfl, fun x hx => hs x hx i⟩
    · exact fun x => he x.1 x.2
    · intro b hb
      funext i x
      exact (readCoeff x (fun j => b j x) (hb.2 x) i).symm
  · refine ⟨fun i x => starRingEnd ℂ (c i x.1), ⟨?_, ?_⟩, ?_⟩
    · intro i
      exact ⟨fun y => starRingEnd ℂ (c i y), fun _ => rfl,
        fun x hx => conjugateSmoothAt (hs x hx i)⟩
    · intro x
      -- The conjugate module keeps addition and twists scalar multiplication.
      change w x.1 = ∑ j, starRingEnd ℂ (starRingEnd ℂ (c j x.1)) • v j x.1
      simpa only [starRingEnd_apply, star_star] using he x.1 x.2
    · intro a ha
      funext i x
      have h : w x.1 = ∑ j, starRingEnd ℂ (a j x) • v j x.1 := ha.2 x
      change a i x = starRingEnd ℂ (c i x.1)
      rw [readCoeff x (fun j => starRingEnd ℂ (a j x)) h i]
      simp only [starRingEnd_apply, star_star]

end Frames

section Fibration

variable {X S E B F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace X] [ChartedSpace E X]
    [TopologicalSpace S] [ChartedSpace B S]

local instance adaptedRealE : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
local instance adaptedRealB : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ ℂ B
local instance adaptedRealF : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
local instance adaptedTowerE : IsScalarTower ℝ ℂ E :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

variable [FiniteDimensional ℝ F]

/-- The image of the actual complex orthogonal lift of the tangent
projection. Vertical positivity supplies its nondegeneracy hypothesis. -/
def kahlerHorizontalSpace {f : X → S} {x : X}
    (a : TangentSequence.AdaptedChart (E := E) (B := B) f F)
    (ha : x ∈ a.chart.source) (formX : Form E)
    (positive : ∀ u : E, realProjection (E := E) (B := B) f x u = 0 →
      u ≠ 0 → 0 < formX u (Complex.I • u))
    (type11 : ∀ u v : E, formX (Complex.I • u) (Complex.I • v) = formX u v) :
    Submodule ℂ E := by
  have nd : VerticallyNondegenerate (realProjection (E := E) (B := B) f x) formX := by
    intro u hu hz
    by_contra hn
    have hi : realProjection (E := E) (B := B) f x (Complex.I • u) =
        Complex.I • realProjection (E := E) (B := B) f x u :=
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, B) f x).map_smul Complex.I u
    have hv : realProjection (E := E) (B := B) f x (Complex.I • u) = 0 := by
      rw [hi, hu, smul_zero]
    exact (ne_of_gt (positive u hu hn)) (hz _ hv)
  exact LinearMap.range (nativeComplexHorizontalLift a ha formX nd type11).val

/-- Smooth adapted frame coefficients in a relatively Kähler fibration.
The two summands of the index type order the vertical vectors before the
horizontal vectors. The pairing g takes its conjugate argument first.
The conjugate vertical section is expressed by its underlying section
of the kernel of the holomorphic tangent projection. The calculation
is uniform in the base form. -/
theorem smoothAdaptedFrameCoefficients
    [FiniteDimensional ℝ E] [FiniteDimensional ℂ B]
    [IsManifold 𝓘(ℂ, E) ∞ X] [IsManifold 𝓘(ℂ, B) ∞ S]
    {m n : ℕ} (_hm : Module.finrank ℂ F = m) (_hn : Module.finrank ℂ B = n)
    (f : X → S)
    (a : X → TangentSequence.AdaptedChart (E := E) (B := B) f F)
    (ha : ∀ x, x ∈ (a x).chart.source)
    (formX : X → Form E) (_ωS : S → Form B)
    (hω : SmoothClosedOneOneInCharts formX)
    (positive : ∀ (x : X) (u : E),
      realProjection (E := E) (B := B) f x u = 0 → u ≠ 0 →
      0 < formX x u (Complex.I • u))
    (U : Set X) (hU : IsOpen U)
    (V : (Fin m ⊕ Fin n) → X → E)
    (hV : ∀ i, SmoothOneZeroOn U (V i))
    (g : X → Conj E →ₗ[ℂ] E →ₗ[ℂ] ℂ)
    (hunit : ∀ x ∈ U, ∀ i j,
      g x (toConj (V i x)) (V j x) = if i = j then 1 else 0)
    (hvertical : ∀ x ∈ U,
      Submodule.span ℂ (Set.range (fun j : Fin m => V (Sum.inl j) x)) =
        (TangentSequence.Vertical (E := E) (B := B) f x : Submodule ℂ E))
    (hhorizontal : ∀ x ∈ U,
      Submodule.span ℂ (Set.range (fun k : Fin n => V (Sum.inr k) x)) =
        kahlerHorizontalSpace (a x) (ha x) (formX x) (positive x) (hω.1 x))
    (A : X → Conj E) (W : X → E)
    (hsA : SmoothOneZeroOn U (fun x => ofConj (A x)))
    (hsW : SmoothOneZeroOn U W)
    (hA : ∀ x ∈ U, ofConj (A x) ∈
      (TangentSequence.Vertical (E := E) (B := B) f x : Submodule ℂ E))
    (hW : ∀ x ∈ U, W x ∈
      kahlerHorizontalSpace (a x) (ha x) (formX x) (positive x) (hω.1 x)) :
    (∃! c : Fin m → U → ℂ, (∀ j, SmoothFrameScalar E U (c j)) ∧
      ∀ x : U, A x.1 = ∑ j, c j x • toConj (V (Sum.inl j) x.1)) ∧
    (∃! b : Fin n → U → ℂ, (∀ k, SmoothFrameScalar E U (b k)) ∧
      ∀ x : U, W x.1 = ∑ k, b k x • V (Sum.inr k) x.1) := by
  let v (j : Fin m) (x : X) := V (Sum.inl j) x
  let u (k : Fin n) (x : X) := V (Sum.inr k) x
  let θ (x : X) (j : Fin m) := g x (toConj (v j x))
  let η (x : X) (k : Fin n) := g x (toConj (u k x))
  have hθ (x : X) (hx : x ∈ U) (i j : Fin m) :
      θ x i (v j x) = if i = j then 1 else 0 := by
    simpa [θ, v] using hunit x hx (Sum.inl i) (Sum.inl j)
  have hη (x : X) (hx : x ∈ U) (i j : Fin n) :
      η x i (u j x) = if i = j then 1 else 0 := by
    simpa [η, u] using hunit x hx (Sum.inr i) (Sum.inr j)
  constructor
  · have hmem (x : X) (hx : x ∈ U) :
        ofConj (A x) ∈ Submodule.span ℂ (Set.range (fun j => v j x)) := by
      change ofConj (A x) ∈ Submodule.span ℂ
        (Set.range (fun j : Fin m => V (Sum.inl j) x))
      rw [hvertical x hx]
      exact hA x hx
    exact (twoFrameExpansions hU v θ (fun j => hV (Sum.inl j)) hθ
      (fun x => ofConj (A x)) hsA hmem).2
  · have hmem (x : X) (hx : x ∈ U) :
        W x ∈ Submodule.span ℂ (Set.range (fun j => u j x)) := by
      change W x ∈ Submodule.span ℂ
        (Set.range (fun j : Fin n => V (Sum.inr j) x))
      rw [hhorizontal x hx]
      exact hW x hx
    exact (twoFrameExpansions hU u η (fun j => hV (Sum.inr j)) hη
      W hsW hmem).1

end Fibration

end ComplexFiberBundle.Geometry.KahlerFibrations

end
