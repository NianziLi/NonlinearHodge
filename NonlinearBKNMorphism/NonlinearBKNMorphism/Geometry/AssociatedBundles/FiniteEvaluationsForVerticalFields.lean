import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section

open Filter
open scoped Classical Topology Manifold ContDiff BigOperators

namespace NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields

/- Li–Sheng, arXiv:2602.13838v3, Extension classes, proof of Corollary 3.8,
   source line 1246. This is the finite-evaluation and direct-image step.
   Holomorphicity is expressed by complex differentiability of all orders
   in complex charts. Tangent vectors use the preferred chart at their
   base point. Principal bundles are presented by holomorphic cocycles,
   with associated fiber coordinates satisfying x_i = g_ij • x_j. -/

universe u v

private theorem composeSmooth {D E F : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : D → E) (g : E → F) (x : D)
    (hf : ContDiffAt ℂ ∞ f x) (hg : ContDiffAt ℂ ∞ g (f x)) :
    ContDiffAt ℂ ∞ (g ∘ f) x :=
  hg.comp x hf

section Coordinates

variable (E : Type*) [NormedAddCommGroup E]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y]

def origin (x : Y) : E := chartAt E x x

theorem back_origin (x : Y) : (chartAt E x).symm (origin E x) = x :=
  (chartAt E x).left_inv (mem_chart_source E x)

theorem back_limit {a x : Y} (hx : x ∈ (chartAt E a).source) :
    Tendsto (chartAt E a).symm (𝓝 (chartAt E a x)) (𝓝 x) := by
  have h := ((chartAt E a).symm.continuousAt ((chartAt E a).map_source hx)).tendsto
  rw [(chartAt E a).left_inv hx] at h
  exact h

variable [NormedSpace ℂ E]

/-- Differential from the preferred tangent coordinates at x to chart a. -/
def frame (a x : Y) : E →L[ℂ] E :=
  fderiv ℂ (fun z => chartAt E a ((chartAt E x).symm z)) (origin E x)

theorem frame_self (x : Y) : frame E x x = ContinuousLinearMap.id ℂ E := by
  have hi : HasFDerivAt (fun z : E => z) (ContinuousLinearMap.id ℂ E)
      (origin E x) := by apply hasFDerivAt_id
  have he : (fun z => chartAt E x ((chartAt E x).symm z)) =ᶠ[𝓝 (origin E x)]
      (fun z : E => z) := by
    filter_upwards [(chartAt E x).open_target.mem_nhds
      ((chartAt E x).map_source (mem_chart_source E x))] with z hz
    exact (chartAt E x).right_inv hz
  exact (hi.congr_of_eventuallyEq he).fderiv

def atFrame (a : Y) (z : E) : (Y → E) →ₗ[ℂ] E :=
  (frame E a ((chartAt E a).symm z)).toLinearMap.comp
    (LinearMap.proj ((chartAt E a).symm z))

theorem atFrame_chart (a x : Y) (hx : x ∈ (chartAt E a).source) (Z : Y → E) :
    atFrame E a (chartAt E a x) Z = frame E a x (Z x) := by
  change frame E a ((chartAt E a).symm (chartAt E a x))
    (Z ((chartAt E a).symm (chartAt E a x))) = _
  rw [(chartAt E a).left_inv hx]

theorem atFrame_origin (x : Y) (Z : Y → E) :
    atFrame E x (origin E x) Z = Z x := by
  change atFrame E x (chartAt E x x) Z = _
  rw [atFrame_chart E x x (mem_chart_source E x), frame_self,
    ContinuousLinearMap.id_apply]

end Coordinates

/-- Compatibility of the complex coordinate charts generating the atlas. -/
def ComplexAtlas (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y] : Prop :=
  ∀ a b x : Y, x ∈ (chartAt E a).source → x ∈ (chartAt E b).source →
    ContDiffAt ℂ ∞ (fun z => chartAt E b ((chartAt E a).symm z)) (chartAt E a x)

/-- Global holomorphic sections of the tangent bundle in chart coordinates. -/
def holFields (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y] : Submodule ℂ (Y → E) where
  carrier := {Z | ∀ a : Y, ContDiffAt ℂ ∞ (fun z => atFrame E a z Z) (origin E a)}
  zero_mem' := by
    intro a
    simp only [map_zero]
    exact contDiffAt_const
  add_mem' := by
    intro Z W hZ hW a
    simp only [map_add]
    exact (hZ a).add (hW a)
  smul_mem' := by
    intro c Z hZ a
    simp only [map_smul]
    exact (contDiffAt_const : ContDiffAt ℂ ∞ (fun _ : E => c) (origin E a)).smul (hZ a)

abbrev ScalarAt (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    {S : Type*} [TopologicalSpace S] [ChartedSpace B S] (u : S → ℂ) (s : S) :=
  ContDiffAt ℂ ∞ (fun z => u ((chartAt B s).symm z)) (origin B s)

/-- Holomorphicity in all linear coordinates of a finite-dimensional space. -/
def VectorHol (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    {S V : Type*} [TopologicalSpace S] [ChartedSpace B S]
    [AddCommGroup V] [Module ℂ V] (u : S → V) (s : S) : Prop :=
  ∀ L : Module.Dual ℂ V, ScalarAt B (fun t => L (u t)) s

/-- Joint holomorphicity of a vertical field in a product chart. -/
def JointHol (B E : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {S Y : Type*}
    [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace Y] [ChartedSpace E Y]
    (W : S → Y → E) (s : S) : Prop :=
  ∀ a : Y, ContDiffAt ℂ ∞
    (fun p : B × E => atFrame E a p.2 (W ((chartAt B s).symm p.1)))
    (origin B s, origin E a)

section LinearAlgebra

/- Selecting a nonzero observation and restricting the remaining observations
   to its kernel constructs a basis of observations, including rank zero. -/
private theorem chooseTests {I : Type v} (d : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M],
      Module.finrank ℂ M ≤ d → ∀ L : I → Module.Dual ℂ M,
      (∀ w : M, (∀ i, L i w = 0) → w = 0) →
      ∃ (m : ℕ) (t : Fin m → I),
        Function.Bijective (fun w : M => fun k => L (t k) w) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro M am mm fm hd L sep
    by_cases hz : ∀ w : M, w = 0
    · refine ⟨0, (fun i => Fin.elim0 i), ?_, ?_⟩
      · intro a b _
        exact (hz a).trans (hz b).symm
      · intro q
        exact ⟨0, funext fun i => Fin.elim0 i⟩
    obtain ⟨v, hv⟩ := not_forall.mp hz
    have hn : ¬ ∀ i, L i v = 0 := fun h => hv (sep v h)
    obtain ⟨i, hi⟩ := not_forall.mp hn
    let W := LinearMap.ker (L i)
    have hproper : W ≠ ⊤ := by
      intro he
      have hm : v ∈ W := by simp [he]
      exact hi (LinearMap.mem_ker.mp hm)
    have hlt : Module.finrank ℂ W < d := by
      refine lt_of_lt_of_le ?_ hd
      refine lt_of_le_of_ne (Submodule.finrank_le W) ?_
      intro heq
      apply hproper
      apply Submodule.eq_top_of_finrank_eq
      exact heq
    let K : I → Module.Dual ℂ W := fun j => (L j).comp W.subtype
    have sk : ∀ w : W, (∀ j, K j w = 0) → w = 0 := by
      intro w hw
      exact Subtype.ext (sep w.val hw)
    obtain ⟨m, t, hinj, hsur⟩ := ih (Module.finrank ℂ W) hlt W le_rfl K sk
    let q : Fin (m + 1) → I := Fin.cons i t
    have q0 : q 0 = i := by simp [q]
    have qs (k : Fin m) : q k.succ = t k := by simp [q]
    refine ⟨m + 1, q, ?_, ?_⟩
    · intro a b hab
      have h0 : L (q 0) a = L (q 0) b := congrFun hab 0
      rw [q0] at h0
      let w : W := ⟨a - b, by
        change L i (a - b) = 0
        rw [map_sub, h0, sub_self]⟩
      have hw : w = 0 := by
        apply hinj
        funext k
        have hk : L (q k.succ) a = L (q k.succ) b := congrFun hab k.succ
        rw [qs] at hk
        change L (t k) (a - b) = L (t k) 0
        rw [map_sub, hk, sub_self, map_zero]
      exact sub_eq_zero.mp (show a - b = 0 from congrArg (fun x : W => x.val) hw)
    · intro y
      let a : M := (y 0 / L i v) • v
      have ha : L i a = y 0 := by
        unfold a
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hi]
      obtain ⟨w, hw⟩ := hsur (fun k => y k.succ - L (t k) a)
      refine ⟨w.val + a, ?_⟩
      funext k
      change L (q k) (w.val + a) = y k
      cases k using Fin.cases with
      | zero =>
        have hw0 : L i w.val = 0 := w.property
        rw [q0, map_add, hw0, zero_add, ha]
      | succ j =>
        have hj : L (t j) w.val = y j.succ - L (t j) a := congrFun hw j
        rw [qs, map_add, hj, sub_add_cancel]

/-- The selected points, their cotangent vectors, and the evaluation equivalence.
    Fin n indexes the n evaluations. -/
structure Samples (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y] where
  point : Fin (Module.finrank ℂ (holFields E Y)) → Y
  cov : Fin (Module.finrank ℂ (holFields E Y)) → (E →L[ℂ] ℂ)
  coords : ↥(holFields E Y) ≃ₗ[ℂ] (Fin (Module.finrank ℂ (holFields E Y)) → ℂ)
  formula : ∀ (Z : holFields E Y) k, coords Z k = cov k (Z.val (point k))

theorem samples_exist (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [FiniteDimensional ℂ E]
    [FiniteDimensional ℂ (holFields E Y)] : Nonempty (Samples E Y) := by
  let L : (Y × (E →L[ℂ] ℂ)) → Module.Dual ℂ (holFields E Y) :=
    fun q => q.2.toLinearMap.comp ((LinearMap.proj q.1).comp (holFields E Y).subtype)
  have sep : ∀ Z : holFields E Y, (∀ q, L q Z = 0) → Z = 0 := by
    intro Z hz
    apply Subtype.ext
    funext y
    change Z.val y = 0
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro l
    exact hz (y, LinearMap.toContinuousLinearMap l)
  obtain ⟨m, t, ht⟩ := chooseTests (Module.finrank ℂ (holFields E Y))
    (holFields E Y) le_rfl L sep
  let f : ↥(holFields E Y) →ₗ[ℂ] (Fin m → ℂ) := LinearMap.pi (fun k => L (t k))
  let e := LinearEquiv.ofBijective f ht
  have hm : Module.finrank ℂ (holFields E Y) = m := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using e.finrank_eq
  subst m
  exact ⟨⟨fun k => (t k).1, fun k => (t k).2, e, fun _ _ => rfl⟩⟩

/-- The annihilator of the observations is zero, so their span is the dual.
    This is the complex analogue of the linear-test argument in
    PaperGeometry.ChernEvaluationSmooth. -/
private theorem detect {B S M I : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace S] [ChartedSpace B S] [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] {v : S → M} {s : S}
    (test : I → Module.Dual ℂ M)
    (sep : ∀ w : M, (∀ i, test i w = 0) → w = 0)
    (ht : ∀ i, ScalarAt B (fun t => test i (v t)) s) : VectorHol B v s := by
  intro L
  let good : Submodule ℂ (Module.Dual ℂ M) :=
    { carrier := {l | ScalarAt B (fun t => l (v t)) s}
      zero_mem' := by
        change ContDiffAt ℂ ∞ (fun _ : B => (0 : ℂ)) (origin B s)
        exact contDiffAt_const
      add_mem' := by
        intro f g hf hg
        change ScalarAt B (fun t => f (v t)) s at hf
        change ScalarAt B (fun t => g (v t)) s at hg
        change ScalarAt B (fun t => f (v t) + g (v t)) s
        exact ContDiffAt.add hf hg
      smul_mem' := by
        intro c f hf
        change ScalarAt B (fun t => f (v t)) s at hf
        change ScalarAt B (fun t => c • f (v t)) s
        exact (contDiffAt_const : ContDiffAt ℂ ∞ (fun _ : B => c) (origin B s)).smul hf }
  have inc : Submodule.span ℂ (Set.range test) ≤ good :=
    Submodule.span_le.mpr (fun _ ⟨i, hi⟩ => hi ▸ ht i)
  change L ∈ good
  apply inc
  apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
  intro w hw
  have he : w = 0 := sep w (fun i => ((Submodule.mem_iInf _).mp hw i : _))
  rw [he]
  exact map_zero L

/-- Expansion in a fixed basis, allowing the linear map to vary holomorphically. -/
private theorem holApply {D M F : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (v : D → M) (T : D → M →ₗ[ℂ] F) (x : D)
    (hv : ∀ L : Module.Dual ℂ M, ContDiffAt ℂ ∞ (fun z => L (v z)) x)
    (hT : ∀ w : M, ContDiffAt ℂ ∞ (fun z => T z w) x) :
    ContDiffAt ℂ ∞ (fun z => T z (v z)) x := by
  let b := Module.finBasis ℂ M
  have he : (fun z => T z (v z)) =
      (fun z => ∑ i, b.repr (v z) i • T z (b i)) := by
    funext z
    calc
      T z (v z) = T z (∑ i, b.repr (v z) i • b i) :=
        congrArg (T z) (b.sum_repr (v z)).symm
      _ = _ := by simp only [map_sum, map_smul]
  rw [he]
  have hs (a : Finset (Fin (Module.finrank ℂ M))) :
      ContDiffAt ℂ ∞ (fun z => ∑ i ∈ a, b.repr (v z) i • T z (b i)) x := by
    induction a using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact contDiffAt_const
    | insert i a hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((hv (b.coord i)).smul (hT (b i))).add ih
  exact hs Finset.univ

end LinearAlgebra

section ProductCharts

variable {B E S Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace Y] [ChartedSpace E Y]

theorem fiberSlice {W : S → Y → E} {s : S} (h : JointHol B E W s) :
    W s ∈ holFields E Y := by
  intro y
  have hi : ContDiffAt ℂ ∞ (fun z : E => (origin B s, z)) (origin E y) := by fun_prop
  have hh := composeSmooth (fun z : E => (origin B s, z))
    (fun p : B × E => atFrame E y p.2 (W ((chartAt B s).symm p.1)))
    (origin E y) hi (h y)
  simpa only [Function.comp_def, back_origin] using hh

theorem pointSlice {W : S → Y → E} {s : S} (h : JointHol B E W s) (y : Y) :
    ContDiffAt ℂ ∞ (fun z => W ((chartAt B s).symm z) y) (origin B s) := by
  have hi : ContDiffAt ℂ ∞ (fun z : B => (z, origin E y)) (origin B s) := by fun_prop
  have hh := composeSmooth (fun z : B => (z, origin E y))
    (fun p : B × E => atFrame E y p.2 (W ((chartAt B s).symm p.1)))
    (origin B s) hi (h y)
  simpa only [Function.comp_def, atFrame_origin] using hh

variable [FiniteDimensional ℂ (holFields E Y)]

theorem vector_of_joint (r : Samples E Y) {v : S → ↥(holFields E Y)} {s : S}
    (h : JointHol B E (fun t => (v t).val) s) : VectorHol B v s := by
  let test : Fin (Module.finrank ℂ (holFields E Y)) → Module.Dual ℂ (holFields E Y) :=
    fun k => (LinearMap.proj k).comp r.coords.toLinearMap
  refine detect test ?_ ?_
  · intro Z hz
    apply r.coords.injective
    funext k
    rw [map_zero]
    exact hz k
  · intro k
    change ScalarAt B (fun t => r.coords (v t) k) s
    simp only [r.formula]
    exact composeSmooth
      (fun z : B => (v ((chartAt B s).symm z)).val (r.point k))
      (fun x : E => r.cov k x) (origin B s)
      (pointSlice h (r.point k)) (r.cov k).contDiff.contDiffAt

theorem joint_of_vector {v : S → ↥(holFields E Y)} {s : S} (h : VectorHol B v s) :
    JointHol B E (fun t => (v t).val) s := by
  intro y
  have h₁ : ContDiffAt ℂ ∞ (fun p : B × E => p.1) (origin B s, origin E y) := by fun_prop
  have h₂ : ContDiffAt ℂ ∞ (fun p : B × E => p.2) (origin B s, origin E y) := by fun_prop
  refine holApply (fun p : B × E => v ((chartAt B s).symm p.1))
    (fun p => (atFrame E y p.2).comp (holFields E Y).subtype)
    (origin B s, origin E y) ?_ ?_
  · intro L
    exact composeSmooth (fun p : B × E => p.1)
      (fun z : B => L (v ((chartAt B s).symm z)))
      (origin B s, origin E y) h₁ (h L)
  · intro Z
    exact composeSmooth (fun p : B × E => p.2)
      (fun z : E => atFrame E y z Z.val)
      (origin B s, origin E y) h₂ (Z.property y)

theorem vector_iff_coords (r : Samples E Y) (v : S → ↥(holFields E Y)) (s : S) :
    VectorHol B v s ↔ ContDiffAt ℂ ∞
      (fun z => r.coords (v ((chartAt B s).symm z))) (origin B s) := by
  constructor
  · intro hv
    exact holApply (fun z => v ((chartAt B s).symm z)) (fun _ => r.coords.toLinearMap)
      (origin B s) hv (fun _ => contDiffAt_const)
  · intro h L
    let T := (L.comp r.coords.symm.toLinearMap).toContinuousLinearMap
    have hh : ContDiffAt ℂ ∞
        (fun z => T (r.coords (v ((chartAt B s).symm z)))) (origin B s) :=
      composeSmooth (fun z : B => r.coords (v ((chartAt B s).symm z)))
        (fun w => T w) (origin B s) h T.contDiff.contDiffAt
    change ContDiffAt ℂ ∞ (fun z => L (r.coords.symm
      (r.coords (v ((chartAt B s).symm z))))) (origin B s) at hh
    simp only [r.coords.symm_apply_apply] at hh
    exact hh

end ProductCharts

/- A section in one product chart is stored by its zero extension. All
   regularity conditions are imposed at points of the chart domain. -/
structure LocalRule (B S F : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace S] [ChartedSpace B S] [AddCommGroup F] [Module ℂ F] where
  regular : (S → F) → S → Prop
  locality : ∀ {s : S} {f g : S → F}, regular f s → g =ᶠ[𝓝 s] f → regular g s
  hzero : ∀ s, regular 0 s
  hadd : ∀ {s : S} {f g : S → F}, regular f s → regular g s → regular (f + g) s
  hscale : ∀ {s : S} {c : S → ℂ} {f : S → F}, ScalarAt B c s → regular f s →
    regular (fun t => c t • f t) s

def vectorRule (B S F : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace S] [ChartedSpace B S] [AddCommGroup F] [Module ℂ F] :
    LocalRule B S F where
  regular := VectorHol B
  locality := by
    intro s f g hf he L
    apply ContDiffAt.congr_of_eventuallyEq (hf L)
    filter_upwards [(back_limit B (mem_chart_source B s)).eventually he] with z hz
    exact congrArg L hz
  hzero := by
    intro s L
    simp only [ScalarAt, Pi.zero_apply, map_zero]
    exact contDiffAt_const
  hadd := by
    intro s f g hf hg L
    simp only [ScalarAt, Pi.add_apply, map_add]
    exact ContDiffAt.add (hf L) (hg L)
  hscale := by
    intro s c f hc hf L
    simp only [ScalarAt, map_smul]
    exact ContDiffAt.smul hc (hf L)

def jointRule (B S E Y : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace S] [ChartedSpace B S] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y] : LocalRule B S (Y → E) where
  regular := JointHol B E
  locality := by
    intro s f g hf he y
    apply (hf y).congr_of_eventuallyEq
    have ht : Tendsto (fun p : B × E => (chartAt B s).symm p.1)
        (𝓝 (origin B s, origin E y)) (𝓝 s) :=
      (back_limit B (mem_chart_source B s)).comp
        (continuous_fst.tendsto (origin B s, origin E y))
    filter_upwards [ht.eventually he] with p hp
    exact congrArg (atFrame E y p.2) hp
  hzero := by
    intro s y
    simp only [Pi.zero_apply, map_zero]
    exact contDiffAt_const
  hadd := by
    intro s f g hf hg y
    simp only [Pi.add_apply, map_add]
    exact (hf y).add (hg y)
  hscale := by
    intro s c f hc hf y
    simp only [map_smul]
    have h₁ : ContDiffAt ℂ ∞ (fun p : B × E => p.1) (origin B s, origin E y) := by
      fun_prop
    have hcs : ContDiffAt ℂ ∞ (fun p : B × E => c ((chartAt B s).symm p.1))
        (origin B s, origin E y) :=
      composeSmooth (fun p : B × E => p.1)
        (fun z : B => c ((chartAt B s).symm z)) (origin B s, origin E y) h₁ hc
    exact hcs.smul (hf y)

def chartSections {B S F : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace S] [ChartedSpace B S] [AddCommGroup F] [Module ℂ F]
    (R : LocalRule B S F) (U : Set S) : Submodule ℂ (S → F) where
  carrier := {w | (∀ s, s ∉ U → w s = 0) ∧ ∀ s ∈ U, R.regular w s}
  zero_mem' := ⟨fun _ _ => rfl, fun s _ => R.hzero s⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨?_, fun s hs => R.hadd (hf.2 s hs) (hg.2 s hs)⟩
    intro s hs
    simp only [Pi.add_apply, hf.1 s hs, hg.1 s hs, zero_add]
  smul_mem' := by
    intro c f hf
    refine ⟨?_, fun s hs => R.hscale (c := fun _ => c) contDiffAt_const (hf.2 s hs)⟩
    intro s hs
    simp only [Pi.smul_apply, hf.1 s hs, smul_zero]

section ChartIdentification

variable (B S : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
  [TopologicalSpace S] [ChartedSpace B S]
  {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]

def asVectors {U : Set S} (w : chartSections (jointRule B S E Y) U) (s : S) :
    holFields E Y :=
  ⟨w.val s, by
    by_cases hs : s ∈ U
    · exact fiberSlice (B := B) (E := E) (W := w.val) (s := s) (w.property.2 s hs)
    · rw [w.property.1 s hs]
      exact (holFields E Y).zero_mem⟩

def chartIdentification [FiniteDimensional ℂ (holFields E Y)] (r : Samples E Y)
    (U : Set S) : ↥(chartSections (jointRule B S E Y) U) ≃ₗ[ℂ]
      ↥(chartSections (vectorRule B S (holFields E Y)) U) where
  toFun w := ⟨asVectors B S w, by
    constructor
    · intro s hs
      exact Subtype.ext (w.property.1 s hs)
    · intro s hs
      exact vector_of_joint (B := B) r (v := asVectors B S w) (s := s)
        (w.property.2 s hs)⟩
  invFun v := ⟨fun s => (v.val s).val, by
    constructor
    · intro s hs
      exact congrArg (fun Z : holFields E Y => Z.val) (v.property.1 s hs)
    · intro s hs
      exact joint_of_vector (B := B) (v := v.val) (s := s) (v.property.2 s hs)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end ChartIdentification

section HolomorphicMaps

variable (B E F : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {S Y Z : Type*} [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace Y] [ChartedSpace E Y] [TopologicalSpace Z] [ChartedSpace F Z]

def ChartHol (f : S → Y) (s : S) : Prop :=
  ContinuousAt f s ∧ ContDiffAt ℂ ∞
    (fun z => chartAt E (f s) (f ((chartAt B s).symm z))) (origin B s)

def pairCoord (f : S → Y → Z) (d : S) (a : Y) (b : Z) (p : B × E) : F :=
  chartAt F b (f ((chartAt B d).symm p.1) ((chartAt E a).symm p.2))

def HolPair (f : S → Y → Z) : Prop :=
  Continuous (fun p : S × Y => f p.1 p.2) ∧
  ∀ d a b s x, s ∈ (chartAt B d).source → x ∈ (chartAt E a).source →
    f s x ∈ (chartAt F b).source →
    ContDiffAt ℂ ∞ (pairCoord B E F f d a b) (chartAt B d s, chartAt E a x)

end HolomorphicMaps

private theorem scalar_comp {B H S G : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace G] [ChartedSpace H G] {f : S → G} {s : S} {w : G → ℂ}
    (hf : ChartHol B H f s) (hw : ScalarAt H w (f s)) :
    ScalarAt B (fun t => w (f t)) s := by
  have h₁ : ContDiffAt ℂ ∞ (fun z => w ((chartAt H (f s)).symm z))
      (chartAt H (f s) (f ((chartAt B s).symm (origin B s)))) := by
    rw [back_origin]
    exact hw
  apply (h₁.comp (origin B s) hf.2).congr_of_eventuallyEq
  have ht := hf.1.tendsto.comp (back_limit B (mem_chart_source B s))
  filter_upwards [ht ((chartAt H (f s)).open_source.mem_nhds
    (mem_chart_source H (f s)))] with z hz
  have hm : f ((chartAt B s).symm z) ∈ (chartAt H (f s)).source := hz
  exact congrArg w ((chartAt H (f s)).left_inv hm).symm

/-- A complex Lie group and its holomorphic action, expressed in charts. -/
structure HolAction (H E G Y : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Group G]
    [TopologicalSpace G] [ChartedSpace H G] [TopologicalSpace Y] [ChartedSpace E Y]
    [MulAction G Y] : Prop where
  groupCharts : ComplexAtlas H G
  fiberCharts : ComplexAtlas E Y
  multiplication : HolPair H H H (fun g h : G => g * h)
  inversion : ∀ g : G, ChartHol H H (fun h : G => h⁻¹) g
  action : HolPair H E E (fun (g : G) (x : Y) => g • x)

section RawAction

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G Y : Type*} [Group G] [TopologicalSpace Y] [ChartedSpace E Y] [MulAction G Y]

def actIn (g : G) (a b : Y) (z : E) : E :=
  chartAt E b (g • (chartAt E a).symm z)

def jac (g : G) (a b x : Y) : E →L[ℂ] E :=
  fderiv ℂ (actIn E g a b) (chartAt E a x)

def actDeriv (g : G) (x : Y) : E →L[ℂ] E := jac E g x (g • x) x

theorem jac_one (a x : Y) : jac E (1 : G) x a x = frame E a x := by
  change fderiv ℂ (fun z => chartAt E a ((1 : G) • (chartAt E x).symm z))
    (chartAt E x x) = fderiv ℂ (fun z => chartAt E a ((chartAt E x).symm z))
    (chartAt E x x)
  simp only [one_smul]

/-- Pushforward at y uses the differential at the inverse image of y. -/
def rawPush (g : G) : (Y → E) →ₗ[ℂ] (Y → E) where
  toFun Z y := actDeriv E g (g⁻¹ • y) (Z (g⁻¹ • y))
  map_add' := by
    intro Z W
    funext y
    exact map_add (actDeriv E g (g⁻¹ • y)) (Z (g⁻¹ • y)) (W (g⁻¹ • y))
  map_smul' := by
    intro c Z
    funext y
    exact map_smul (actDeriv E g (g⁻¹ • y)) c (Z (g⁻¹ • y))

theorem rawPush_smul (g : G) (Z : Y → E) (x : Y) :
    rawPush E g Z (g • x) = actDeriv E g x (Z x) := by
  change actDeriv E g (g⁻¹ • (g • x)) (Z (g⁻¹ • (g • x))) = _
  rw [inv_smul_smul]

theorem rawPush_one (Z : Y → E) : rawPush E (1 : G) Z = Z := by
  funext x
  have h := rawPush_smul E (1 : G) Z x
  simpa only [one_smul, actDeriv, jac_one, frame_self, ContinuousLinearMap.id_apply] using h

end RawAction

section ActionCalculus

variable {H E G Y : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [Group G]
  [TopologicalSpace G] [ChartedSpace H G] [TopologicalSpace Y] [ChartedSpace E Y]
  [MulAction G Y]

private theorem sliceDeriv (A : HolAction H E G Y) (d g : G) (a b x : Y)
    (hg : g ∈ (chartAt H d).source) (hx : x ∈ (chartAt E a).source)
    (hb : g • x ∈ (chartAt E b).source) :
    HasFDerivAt (actIn E g a b)
      ((fderiv ℂ (pairCoord H E E (fun (k : G) (y : Y) => k • y) d a b)
        (chartAt H d g, chartAt E a x)).comp (ContinuousLinearMap.inr ℂ H E))
      (chartAt E a x) := by
  have hf := (A.action.2 d a b g x hg hx hb).differentiableAt (by simp)
  have hc : HasFDerivAt (fun _ : E => chartAt H d g) (0 : E →L[ℂ] H)
      (chartAt E a x) := by apply hasFDerivAt_const
  have hi : HasFDerivAt (fun z : E => z) (ContinuousLinearMap.id ℂ E)
      (chartAt E a x) := by apply hasFDerivAt_id
  have hin : HasFDerivAt (fun z : E => (chartAt H d g, z))
      (ContinuousLinearMap.inr ℂ H E) (chartAt E a x) := hc.prodMk hi
  apply (hf.hasFDerivAt.comp (chartAt E a x) hin).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun z => by
    simp only [Function.comp_apply, pairCoord, actIn, (chartAt H d).left_inv hg])

private theorem jac_mul (A : HolAction H E G Y) (g h : G) (a b c x : Y)
    (ha : x ∈ (chartAt E a).source) (hb : h • x ∈ (chartAt E b).source)
    (hc : g • (h • x) ∈ (chartAt E c).source) :
    jac E (g * h) a c x = (jac E g b c (h • x)).comp (jac E h a b x) := by
  have h₁ : HasFDerivAt (actIn E h a b) (jac E h a b x) (chartAt E a x) :=
    (sliceDeriv A h h a b x (mem_chart_source H h) ha hb).differentiableAt.hasFDerivAt
  have he : actIn E h a b (chartAt E a x) = chartAt E b (h • x) := by
    simp only [actIn, (chartAt E a).left_inv ha]
  have h₂ : HasFDerivAt (actIn E g b c) (jac E g b c (h • x))
      (actIn E h a b (chartAt E a x)) := by
    rw [he]
    exact (sliceDeriv A g g b c (h • x) (mem_chart_source H g) hb hc).differentiableAt.hasFDerivAt
  have ht : Tendsto (fun _ : E => h) (𝓝 (chartAt E a x)) (𝓝 h) := tendsto_const_nhds
  have hy : Tendsto (fun z => h • (chartAt E a).symm z)
      (𝓝 (chartAt E a x)) (𝓝 (h • x)) :=
    (A.action.1.tendsto (h, x)).comp (ht.prodMk_nhds (back_limit E ha))
  have eq : actIn E (g * h) a c =ᶠ[𝓝 (chartAt E a x)]
      actIn E g b c ∘ actIn E h a b := by
    filter_upwards [hy ((chartAt E b).open_source.mem_nhds hb)] with z hz
    have hz' : h • (chartAt E a).symm z ∈ (chartAt E b).source := hz
    simp only [Function.comp_apply, actIn, mul_smul, (chartAt E b).left_inv hz']
  exact ((h₂.comp (chartAt E a x) h₁).congr_of_eventuallyEq eq).fderiv

theorem actDeriv_mul (A : HolAction H E G Y) (g h : G) (x : Y) :
    actDeriv E (g * h) x = (actDeriv E g (h • x)).comp (actDeriv E h x) := by
  unfold actDeriv
  rw [mul_smul]
  exact jac_mul A g h x (h • x) (g • (h • x)) x (mem_chart_source E x)
    (mem_chart_source E (h • x)) (mem_chart_source E (g • (h • x)))

theorem rawPush_mul (A : HolAction H E G Y) (g h : G) (Z : Y → E) :
    rawPush E (g * h) Z = rawPush E g (rawPush E h Z) := by
  funext y
  obtain ⟨x, rfl⟩ : ∃ x : Y, (g * h) • x = y :=
    ⟨(g * h)⁻¹ • y, smul_inv_smul (g * h) y⟩
  rw [rawPush_smul, mul_smul, rawPush_smul, rawPush_smul, actDeriv_mul A,
    ContinuousLinearMap.comp_apply]

/-- The fiber derivative in arbitrary overlapping tangent frames. -/
private theorem frame_action (A : HolAction H E G Y) (d g : G) (a b x : Y)
    (hg : g ∈ (chartAt H d).source) (ha : x ∈ (chartAt E a).source)
    (hb : g • x ∈ (chartAt E b).source) (v : E) :
    frame E b (g • x) (actDeriv E g x v) =
      fderiv ℂ (pairCoord H E E (fun (k : G) (y : Y) => k • y) d a b)
        (chartAt H d g, chartAt E a x) (0, frame E a x v) := by
  have h₁ := jac_mul A 1 g x (g • x) b x (mem_chart_source E x)
    (mem_chart_source E (g • x)) (by simpa only [one_smul] using hb)
  have h₂ := jac_mul A g 1 x a b x (mem_chart_source E x)
    (by simpa only [one_smul] using ha) (by simpa only [one_smul] using hb)
  simp only [one_mul, mul_one, one_smul, jac_one] at h₁ h₂
  have he : frame E b (g • x) (actDeriv E g x v) = jac E g a b x (frame E a x v) :=
    congrArg (fun T : E →L[ℂ] E => T v) (h₁.symm.trans h₂)
  exact he.trans (congrArg (fun T : E →L[ℂ] E => T (frame E a x v))
    (sliceDeriv A d g a b x hg ha hb).fderiv)

private theorem inverse_action_chart (A : HolAction H E G Y) (g : G) (b : Y) :
    ContDiffAt ℂ ∞ (fun p : H × E => chartAt E (g⁻¹ • b)
      (((chartAt H g).symm p.1)⁻¹ • (chartAt E b).symm p.2))
      (origin H g, origin E b) := by
  let a := g⁻¹ • b
  let p₀ := (origin H g, origin E b)
  let r (p : H × E) := (chartAt H g).symm p.1
  let y (p : H × E) := (chartAt E b).symm p.2
  have hr₀ : r p₀ = g := back_origin H g
  have tr : Tendsto r (𝓝 p₀) (𝓝 g) :=
    (back_limit H (mem_chart_source H g)).comp (continuous_fst.tendsto p₀)
  have ti : Tendsto (fun p => (r p)⁻¹) (𝓝 p₀) (𝓝 (g⁻¹)) :=
    (A.inversion g).1.tendsto.comp tr
  have hfst : ContDiffAt ℂ ∞ (fun p : H × E => p.1) p₀ := by fun_prop
  have hsnd : ContDiffAt ℂ ∞ (fun p : H × E => p.2) p₀ := by fun_prop
  let m (p : H × E) := (chartAt H (g⁻¹) ((r p)⁻¹), p.2)
  have hi : ContDiffAt ℂ ∞ (fun p => chartAt H (g⁻¹) ((r p)⁻¹)) p₀ :=
    composeSmooth (fun p : H × E => p.1)
      (fun z : H => chartAt H (g⁻¹) (((chartAt H g).symm z)⁻¹))
      p₀ hfst (A.inversion g).2
  have hm : ContDiffAt ℂ ∞ m p₀ := hi.prodMk hsnd
  have hback : ContDiffAt ℂ ∞
      (pairCoord H E E (fun (k : G) (w : Y) => k • w) (g⁻¹) b a) (m p₀) := by
    change ContDiffAt ℂ ∞ _ (chartAt H (g⁻¹) ((r p₀)⁻¹), origin E b)
    rw [hr₀]
    exact A.action.2 (g⁻¹) b a (g⁻¹) b (mem_chart_source H (g⁻¹))
      (mem_chart_source E b) (mem_chart_source E a)
  apply (hback.comp p₀ hm).congr_of_eventuallyEq
  filter_upwards [ti ((chartAt H (g⁻¹)).open_source.mem_nhds
    (mem_chart_source H (g⁻¹)))] with p hp
  have hp' : (r p)⁻¹ ∈ (chartAt H (g⁻¹)).source := hp
  change chartAt E a ((r p)⁻¹ • y p) = chartAt E a
    (((chartAt H (g⁻¹)).symm (chartAt H (g⁻¹) ((r p)⁻¹))) • y p)
  rw [(chartAt H (g⁻¹)).left_inv hp']

/-- Joint holomorphicity of the pushforward of a fixed holomorphic field. -/
theorem push_joint (A : HolAction H E G Y) (g : G) (Z : holFields E Y) :
    JointHol H E (fun k => rawPush E k Z.val) g := by
  intro b
  let a := g⁻¹ • b
  let p₀ := (origin H g, origin E b)
  let r (p : H × E) := (chartAt H g).symm p.1
  let y (p : H × E) := (chartAt E b).symm p.2
  let x (p : H × E) := (r p)⁻¹ • y p
  let z (p : H × E) := chartAt E a (x p)
  have hr₀ : r p₀ = g := back_origin H g
  have hy₀ : y p₀ = b := back_origin E b
  have hx₀ : x p₀ = a := by unfold x; rw [hr₀, hy₀]
  have hz₀ : z p₀ = origin E a := congrArg (fun t => chartAt E a t) hx₀
  have tr : Tendsto r (𝓝 p₀) (𝓝 g) :=
    (back_limit H (mem_chart_source H g)).comp (continuous_fst.tendsto p₀)
  have ty : Tendsto y (𝓝 p₀) (𝓝 b) :=
    (back_limit E (mem_chart_source E b)).comp (continuous_snd.tendsto p₀)
  have ti : Tendsto (fun p => (r p)⁻¹) (𝓝 p₀) (𝓝 (g⁻¹)) :=
    (A.inversion g).1.tendsto.comp tr
  have tx : Tendsto x (𝓝 p₀) (𝓝 a) :=
    (A.action.1.tendsto (g⁻¹, b)).comp (ti.prodMk_nhds ty)
  have hfst : ContDiffAt ℂ ∞ (fun p : H × E => p.1) p₀ := by fun_prop
  have hz : ContDiffAt ℂ ∞ z p₀ := inverse_action_chart A g b
  let F := pairCoord H E E (fun (k : G) (w : Y) => k • w) g a b
  have hab : g • a ∈ (chartAt E b).source := by
    unfold a
    rw [smul_inv_smul]
    exact mem_chart_source E b
  have hF : ContDiffAt ℂ ∞ F (p₀.1, z p₀) := by
    rw [hz₀]
    exact A.action.2 g a b g a (mem_chart_source H g) (mem_chart_source E a) hab
  have hd : ContDiffAt ℂ ∞ (fderiv ℂ F) (p₀.1, z p₀) :=
    hF.fderiv_right (by simp)
  have hD : ContDiffAt ℂ ∞ (fun p => fderiv ℂ F (p.1, z p)) p₀ :=
    hd.comp p₀ (hfst.prodMk hz)
  have hZ : ContDiffAt ℂ ∞ (fun p => atFrame E a (z p) Z.val) p₀ := by
    have h : ContDiffAt ℂ ∞ (fun w => atFrame E a w Z.val) (z p₀) := by
      rw [hz₀]
      exact Z.property a
    exact h.comp p₀ hz
  have hV : ContDiffAt ℂ ∞ (fun p => ((0 : H), atFrame E a (z p) Z.val)) p₀ :=
    contDiffAt_const.prodMk hZ
  apply (hD.clm_apply hV).congr_of_eventuallyEq
  have ht : ∀ᶠ p in 𝓝 p₀, p.1 ∈ (chartAt H g).target :=
    (continuous_fst.tendsto p₀) ((chartAt H g).open_target.mem_nhds
      ((chartAt H g).map_source (mem_chart_source H g)))
  filter_upwards [ht, tx ((chartAt E a).open_source.mem_nhds (mem_chart_source E a)),
    ty ((chartAt E b).open_source.mem_nhds (mem_chart_source E b))] with p hp hxa hyb
  have hx : x p ∈ (chartAt E a).source := hxa
  have hy : y p ∈ (chartAt E b).source := hyb
  have hr : chartAt H g (r p) = p.1 := (chartAt H g).right_inv hp
  have he : r p • x p = y p := smul_inv_smul (r p) (y p)
  have hb : r p • x p ∈ (chartAt E b).source := by rw [he]; exact hy
  have h := frame_action A g (r p) a b (x p) ((chartAt H g).map_target hp)
    hx hb (Z.val (x p))
  rw [he, hr] at h
  change frame E b (y p) (actDeriv E (r p) (x p) (Z.val (x p))) =
    fderiv ℂ F (p.1, chartAt E a (x p))
      (0, atFrame E a (chartAt E a (x p)) Z.val)
  rw [atFrame_chart E a (x p) hx]
  exact h

private theorem pushed_mem (A : HolAction H E G Y) (g : G) (Z : holFields E Y) :
    rawPush E g Z.val ∈ holFields E Y := by
  have h : JointHol H E (fun k : G => rawPush E k Z.val) g := push_joint A g Z
  exact fiberSlice (B := H) (E := E) (S := G) (Y := Y)
    (W := fun k : G => rawPush E k Z.val) (s := g) h

def pushed (A : HolAction H E G Y) (g : G) (Z : holFields E Y) : holFields E Y :=
  ⟨rawPush E g Z.val, pushed_mem A g Z⟩

theorem pushed_one (A : HolAction H E G Y) (Z : holFields E Y) : pushed A 1 Z = Z := by
  apply Subtype.ext
  exact rawPush_one (G := G) E Z.val

theorem pushed_mul (A : HolAction H E G Y) (g h : G) (Z : holFields E Y) :
    pushed A (g * h) Z = pushed A g (pushed A h Z) := by
  apply Subtype.ext
  exact rawPush_mul A g h Z.val

def pushEquiv (A : HolAction H E G Y) (g : G) :
    ↥(holFields E Y) ≃ₗ[ℂ] ↥(holFields E Y) where
  toFun := pushed A g
  invFun := pushed A g⁻¹
  left_inv := by
    intro Z
    rw [← pushed_mul, inv_mul_cancel, pushed_one]
  right_inv := by
    intro Z
    rw [← pushed_mul, mul_inv_cancel, pushed_one]
  map_add' := fun Z W => Subtype.ext (map_add (rawPush E g) Z.val W.val)
  map_smul' := fun c Z => Subtype.ext (map_smul (rawPush E g) c Z.val)

def pushHom (A : HolAction H E G Y) :
    G →* (↥(holFields E Y) ≃ₗ[ℂ] ↥(holFields E Y)) where
  toFun := pushEquiv A
  map_one' := by
    apply LinearEquiv.ext
    intro Z
    exact pushed_one A Z
  map_mul' := by
    intro g h
    apply LinearEquiv.ext
    intro Z
    exact pushed_mul A g h Z

theorem pushHom_val (A : HolAction H E G Y) (g : G) (Z : holFields E Y) :
    (pushHom A g Z).val = rawPush E g Z.val := rfl

theorem kernel_trivial (A : HolAction H E G Y) :
    (MulAction.toPermHom G Y).ker ≤ (pushHom A).ker := by
  intro g hg
  change MulAction.toPermHom G Y g = 1 at hg
  have fix (y : Y) : g • y = y := congrArg (fun e : Equiv.Perm Y => e y) hg
  change pushHom A g = 1
  apply LinearEquiv.ext
  intro Z
  apply Subtype.ext
  rw [pushHom_val]
  funext y
  change rawPush E g Z.val y = Z.val y
  have h := rawPush_smul E g Z.val y
  rw [fix y] at h
  have hd : actDeriv E g y = frame E y y := by
    change fderiv ℂ (fun z => chartAt E (g • y) (g • (chartAt E y).symm z))
      (chartAt E y y) = fderiv ℂ (fun z => chartAt E y ((chartAt E y).symm z))
      (chartAt E y y)
    simp only [fix]
  simpa only [hd, frame_self, ContinuousLinearMap.id_apply] using h

end ActionCalculus

abbrev Effective (G Y : Type*) [Group G] [MulAction G Y] :=
  G ⧸ (MulAction.toPermHom G Y).ker

def toEffective (G Y : Type*) [Group G] [MulAction G Y] : G →* Effective G Y :=
  QuotientGroup.mk' (MulAction.toPermHom G Y).ker

abbrev EffRep (G E Y : Type*) [Group G] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [MulAction G Y] :=
  Effective G Y →* (↥(holFields E Y) ≃ₗ[ℂ] ↥(holFields E Y))

section EffectiveAction

variable {H E G Y : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [Group G]
  [TopologicalSpace G] [ChartedSpace H G] [TopologicalSpace Y] [ChartedSpace E Y]
  [MulAction G Y]

/-- The representation descended through the actual kernel of the action on Y. -/
def effectivePush (A : HolAction H E G Y) : EffRep G E Y :=
  QuotientGroup.lift (MulAction.toPermHom G Y).ker (pushHom A) (kernel_trivial A)

theorem effectivePush_val (A : HolAction H E G Y) (g : G) (Z : holFields E Y) :
    (effectivePush A (toEffective G Y g) Z).val = rawPush E g Z.val :=
  pushHom_val A g Z

theorem effectivePush_formula (A : HolAction H E G Y) (g : G) (Z : holFields E Y)
    (y : Y) : (effectivePush A (toEffective G Y g) Z).val (g • y) =
      actDeriv E g y (Z.val y) := by
  rw [effectivePush_val]
  exact rawPush_smul E g Z.val y

theorem action_regular [FiniteDimensional ℂ (holFields E Y)]
    (r : Samples E Y) (A : HolAction H E G Y) (g : G) (Z : holFields E Y) :
    VectorHol H (fun k => effectivePush A (toEffective G Y k) Z) g := by
  apply vector_of_joint r
  simp only [effectivePush_val]
  exact push_joint A g Z

end EffectiveAction

/- Sections are dependent functions on the subtype of points of an open set.
   This gives their pointwise complex module structure. The following
   construction proves locality, restriction, scalar multiplication and gluing. -/

abbrev Raw {S : Type*} (T : S → Type*) (U : Set S) := (s : U) → T s.val

structure AtlasSections (B S ι F : Type*) (T : S → Type*)
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [AddCommGroup F] [Module ℂ F] [∀ s, AddCommGroup (T s)] [∀ s, Module ℂ (T s)] where
  dom : ι → Set S
  opened : ∀ i, IsOpen (dom i)
  covers : ∀ s, ∃ i, s ∈ dom i
  coord : ∀ s, {i : ι // s ∈ dom i} → T s →ₗ[ℂ] F
  law : LocalRule B S F

namespace AtlasSections

variable {B ι F : Type*} {S : Type u} {T : S → Type*}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace S] [ChartedSpace B S]
  [AddCommGroup F] [Module ℂ F] [∀ s, AddCommGroup (T s)] [∀ s, Module ℂ (T s)]

def read (Q : AtlasSections B S ι F T) {U : Set S} (w : Raw T U) (i : ι) (s : S) : F :=
  if h : s ∈ U ∧ s ∈ Q.dom i then Q.coord s ⟨i, h.2⟩ (w ⟨s, h.1⟩) else 0

theorem read_on (Q : AtlasSections B S ι F T) {U : Set S} (w : Raw T U)
    {i : ι} {s : S} (hs : s ∈ U) (hi : s ∈ Q.dom i) :
    Q.read w i s = Q.coord s ⟨i, hi⟩ (w ⟨s, hs⟩) := by
  unfold read
  rw [dite_eq_left (And.intro hs hi)]

theorem read_off (Q : AtlasSections B S ι F T) {U : Set S} (w : Raw T U)
    {i : ι} {s : S} (h : ¬ (s ∈ U ∧ s ∈ Q.dom i)) : Q.read w i s = 0 := by
  unfold read
  rw [dite_eq_right h]

theorem read_zero (Q : AtlasSections B S ι F T) (U : Set S) (i : ι) :
    Q.read (0 : Raw T U) i = 0 := by
  funext s
  by_cases h : s ∈ U ∧ s ∈ Q.dom i
  · rw [Q.read_on (0 : Raw T U) (i := i) h.1 h.2]
    exact map_zero (Q.coord s ⟨i, h.2⟩)
  · exact Q.read_off (0 : Raw T U) (i := i) (s := s) h

theorem read_add (Q : AtlasSections B S ι F T) {U : Set S} (w v : Raw T U) (i : ι) :
    Q.read (w + v) i = Q.read w i + Q.read v i := by
  funext s
  by_cases h : s ∈ U ∧ s ∈ Q.dom i
  · rw [Pi.add_apply, Q.read_on (w + v) (i := i) h.1 h.2,
      Q.read_on w (i := i) h.1 h.2, Q.read_on v (i := i) h.1 h.2]
    exact map_add (Q.coord s ⟨i, h.2⟩) (w ⟨s, h.1⟩) (v ⟨s, h.1⟩)
  · simp only [read, dite_eq_right h, Pi.add_apply, zero_add]

theorem read_scale (Q : AtlasSections B S ι F T) {U : Set S} (c : S → ℂ)
    (w : Raw T U) (i : ι) :
    Q.read (U := U) (fun s => c s.val • w s) i = fun s => c s • Q.read w i s := by
  funext s
  by_cases h : s ∈ U ∧ s ∈ Q.dom i
  · simp only [read, dite_eq_left h, map_smul]
  · simp only [read, dite_eq_right h, smul_zero]

/-- The module of sections satisfying the coordinate regularity condition. -/
def obj (Q : AtlasSections B S ι F T) (U : Set S) : Submodule ℂ (Raw T U) where
  carrier := {w | ∀ i s, s ∈ U → s ∈ Q.dom i → Q.law.regular (Q.read w i) s}
  zero_mem' := by
    intro i s hs hi
    rw [Q.read_zero]
    exact Q.law.hzero s
  add_mem' := by
    intro w v hw hv i s hs hi
    rw [Q.read_add]
    exact Q.law.hadd (hw i s hs hi) (hv i s hs hi)
  smul_mem' := by
    intro c w hw i s hs hi
    have he : Q.read (U := U) (c • w) i = fun t => c • Q.read w i t :=
      Q.read_scale (fun _ => c) w i
    rw [he]
    exact Q.law.hscale (c := fun _ => c) contDiffAt_const (hw i s hs hi)

def restrict (Q : AtlasSections B S ι F T) {U W : Set S} (ho : IsOpen W)
    (e : W ⊆ U) (w : Q.obj U) : Q.obj W :=
  ⟨fun s => w.val ⟨s.val, e s.property⟩, by
    intro i s hs hi
    apply Q.law.locality (w.property i s (e hs) hi)
    filter_upwards [ho.mem_nhds hs, (Q.opened i).mem_nhds hi] with t ht hit
    rw [Q.read_on (U := W) _ (i := i) ht hit,
      Q.read_on w.val (i := i) (e ht) hit]⟩

def multiply (Q : AtlasSections B S ι F T) {U : Set S} (c : S → ℂ)
    (hc : ∀ s ∈ U, ScalarAt B c s) (w : Q.obj U) : Q.obj U :=
  ⟨fun s => c s.val • w.val s, by
    intro i s hs hi
    rw [Q.read_scale c w.val i]
    exact Q.law.hscale (hc s hs) (w.property i s hs hi)⟩

def Glues (Q : AtlasSections B S ι F T) : Prop :=
  ∀ (κ : Type u) (U : κ → Set S), (∀ k, IsOpen (U k)) →
    ∀ w : (k : κ) → ↥(Q.obj (U k)),
    (∀ k l s (hk : s ∈ U k) (hl : s ∈ U l),
      (w k).val ⟨s, hk⟩ = (w l).val ⟨s, hl⟩) →
    ∃! v : Q.obj (⋃ k, U k), ∀ k s (hs : s ∈ U k),
      v.val ⟨s, Set.mem_iUnion.mpr ⟨k, hs⟩⟩ = (w k).val ⟨s, hs⟩

theorem glues (Q : AtlasSections B S ι F T) : Q.Glues := by
  intro κ U ho w hw
  let a (s : S) (hs : s ∈ ⋃ k, U k) : κ := (Set.mem_iUnion.mp hs).choose
  have ha (s : S) (hs : s ∈ ⋃ k, U k) : s ∈ U (a s hs) :=
    (Set.mem_iUnion.mp hs).choose_spec
  let f : Raw T (⋃ k, U k) := fun s =>
    (w (a s.val s.property)).val ⟨s.val, ha s.val s.property⟩
  have inc (k : κ) (s : S) (hs : s ∈ U k) : s ∈ ⋃ j, U j :=
    Set.mem_iUnion.mpr ⟨k, hs⟩
  have agree (k : κ) (s : S) (hs : s ∈ U k) :
      f ⟨s, inc k s hs⟩ = (w k).val ⟨s, hs⟩ :=
    hw _ k s (ha s (inc k s hs)) hs
  have hf : f ∈ Q.obj (⋃ k, U k) := by
    intro i s hs hi
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hs
    apply Q.law.locality ((w k).property i s hk hi)
    filter_upwards [(ho k).mem_nhds hk, (Q.opened i).mem_nhds hi] with t ht hit
    rw [Q.read_on f (i := i) (inc k t ht) hit,
      Q.read_on (w k).val (i := i) ht hit, agree k t ht]
  refine ⟨⟨f, hf⟩, agree, ?_⟩
  intro v hv
  apply Subtype.ext
  funext s
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp s.property
  exact (hv k s.val hk).trans (agree k s.val hk).symm

end AtlasSections

/-- An isomorphism on every open, natural under restriction and linear over
    the holomorphic functions on that open. -/
structure SectionIso {B S ι F K : Type*} {T : S → Type*} {R : S → Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup K] [Module ℂ K]
    [∀ s, AddCommGroup (T s)] [∀ s, Module ℂ (T s)]
    [∀ s, AddCommGroup (R s)] [∀ s, Module ℂ (R s)]
    (D : AtlasSections B S ι F T) (C : AtlasSections B S ι K R) where
  iso : ∀ U : Set S, ↥(D.obj U) ≃ₗ[ℂ] ↥(C.obj U)
  natural : ∀ (U W : Set S) (ho : IsOpen W) (e : W ⊆ U) (w : D.obj U),
    iso W (D.restrict ho e w) = C.restrict ho e (iso U w)
  overFunctions : ∀ (U : Set S) (c : S → ℂ) (hc : ∀ s ∈ U, ScalarAt B c s)
    (w : D.obj U), iso U (D.multiply c hc w) = C.multiply c hc (iso U w)

/-- Holomorphic principal-bundle cocycle on an arbitrary open cover.
    Transition functions are used only on the corresponding intersections. -/
structure Principal (B H S G ι : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [TopologicalSpace S] [ChartedSpace B S]
    [Group G] [TopologicalSpace G] [ChartedSpace H G] where
  baseCharts : ComplexAtlas B S
  dom : ι → Set S
  opened : ∀ i, IsOpen (dom i)
  covers : ∀ s, ∃ i, s ∈ dom i
  g : ι → ι → S → G
  unit : ∀ i s, s ∈ dom i → g i i s = 1
  cocycle : ∀ i j k s, s ∈ dom i → s ∈ dom j → s ∈ dom k →
    g i j s * g j k s = g i k s
  hol : ∀ i j s, s ∈ dom i → s ∈ dom j → ChartHol B H (g i j) s

namespace Principal

variable {B H S G ι : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [TopologicalSpace S] [ChartedSpace B S]
  [Group G] [TopologicalSpace G] [ChartedSpace H G] (P : Principal B H S G ι)

abbrev Index (s : S) := {i : ι // s ∈ P.dom i}

def tr {s : S} (i j : P.Index s) : G := P.g i.val j.val s

theorem tr_self {s : S} (i : P.Index s) : P.tr i i = 1 := P.unit i.val s i.property

theorem tr_mul {s : S} (i j k : P.Index s) : P.tr i j * P.tr j k = P.tr i k :=
  P.cocycle i.val j.val k.val s i.property j.property k.property

/-- The associated fiber consists of mutually compatible fiber coordinates.
    The left regular action on G gives the principal fiber itself. -/
abbrev Fiber (Y : Type*) [MulAction G Y] (s : S) :=
  {x : P.Index s → Y // ∀ i j, x i = P.tr i j • x j}

abbrev Total (Y : Type*) [MulAction G Y] := Σ s : S, P.Fiber Y s

def projection {Y : Type*} [MulAction G Y] (x : P.Total Y) : S := x.1

def fiberChart (Y : Type*) [MulAction G Y] {s : S} (i : P.Index s) :
    P.Fiber Y s ≃ Y where
  toFun x := x.val i
  invFun y := ⟨fun j => P.tr j i • y, by
    intro j k
    change P.tr j i • y = P.tr j k • (P.tr k i • y)
    rw [← mul_smul, P.tr_mul]⟩
  left_inv := by
    intro x
    apply Subtype.ext
    funext j
    exact (x.property j i).symm
  right_inv := by
    intro y
    change P.tr i i • y = y
    rw [P.tr_self, one_smul]

/-- Transition functions of the principal bundle divided by the action kernel. -/
def effTr (Y : Type*) [MulAction G Y] (i j : ι) (s : S) : Effective G Y :=
  toEffective G Y (P.g i j s)

theorem effTr_mul (Y : Type*) [MulAction G Y] (i j k : ι) (s : S)
    (hi : s ∈ P.dom i) (hj : s ∈ P.dom j) (hk : s ∈ P.dom k) :
    P.effTr Y i j s * P.effTr Y j k s = P.effTr Y i k s := by
  unfold effTr
  rw [← map_mul, P.cocycle i j k s hi hj hk]

section Fibers

variable (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [MulAction G Y]

/-- The fiber components of vertical tangent vectors transform by the
    differential of the fiber coordinate change with the base fixed. -/
def verticalValue {s : S} (x : P.Fiber Y s) : Submodule ℂ (P.Index s → E) where
  carrier := {v | ∀ i j, v i = actDeriv E (P.tr i j) (x.val j) (v j)}
  zero_mem' := by
    intro i j
    simp only [Pi.zero_apply, map_zero]
  add_mem' := by
    intro v w hv hw i j
    simp only [Pi.add_apply, map_add, hv i j, hw i j]
  smul_mem' := by
    intro c v hv i j
    simp only [Pi.smul_apply, map_smul, hv i j]

abbrev verticalFamily (s : S) := (x : P.Fiber Y s) → ↥(P.verticalValue E Y x)

def verticalCoord (s : S) (i : P.Index s) : P.verticalFamily E Y s →ₗ[ℂ] (Y → E) where
  toFun w y := (w ((P.fiberChart Y i).symm y)).val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem verticalCoord_at {s : S} (i : P.Index s) (w : P.verticalFamily E Y s)
    (x : P.Fiber Y s) : P.verticalCoord E Y s i w (x.val i) = (w x).val i :=
  congrArg (fun t => (w t).val i) ((P.fiberChart Y i).symm_apply_apply x)

theorem verticalCoord_change {s : S} (i j : P.Index s) (w : P.verticalFamily E Y s) :
    P.verticalCoord E Y s i w = rawPush E (P.tr i j) (P.verticalCoord E Y s j w) := by
  funext y
  obtain ⟨x, rfl⟩ := (P.fiberChart Y i).surjective y
  change P.verticalCoord E Y s i w (x.val i) =
    rawPush E (P.tr i j) (P.verticalCoord E Y s j w) (x.val i)
  rw [P.verticalCoord_at E Y i w x, x.property i j, rawPush_smul,
    P.verticalCoord_at E Y j w x]
  exact (w x).property i j

/-- Sections over U are vertical tangent fields over the inverse image of U,
    jointly holomorphic in every associated product chart. The dependent
    function on U and on its fibers is the curried section on the inverse image. -/
def directImage : AtlasSections B S ι (Y → E) (P.verticalFamily E Y) where
  dom := P.dom
  opened := P.opened
  covers := P.covers
  coord := P.verticalCoord E Y
  law := jointRule B S E Y

/-- The fiber of the associated vector bundle for the quotient principal cocycle. -/
def associatedValue (ρ : EffRep G E Y) (s : S) :
    Submodule ℂ (P.Index s → ↥(holFields E Y)) where
  carrier := {v | ∀ i j, v i = ρ (P.effTr Y i.val j.val s) (v j)}
  zero_mem' := by
    intro i j
    simp only [Pi.zero_apply, map_zero]
  add_mem' := by
    intro v w hv hw i j
    simp only [Pi.add_apply, map_add, hv i j, hw i j]
  smul_mem' := by
    intro c v hv i j
    simp only [Pi.smul_apply, map_smul, hv i j]

abbrev associatedFamily (ρ : EffRep G E Y) (s : S) := ↥(P.associatedValue E Y ρ s)

def associatedSections (ρ : EffRep G E Y) :
    AtlasSections B S ι (holFields E Y) (P.associatedFamily E Y ρ) where
  dom := P.dom
  opened := P.opened
  covers := P.covers
  coord s i := (LinearMap.proj i).comp (P.associatedValue E Y ρ s).subtype
  law := vectorRule B S (holFields E Y)

end Fibers

section Descent

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [MulAction G Y]

private theorem coordinate_mem {U : Set S} (w : (P.directImage E Y).obj U)
    (s : S) (hs : s ∈ U) (i : P.Index s) :
    P.verticalCoord E Y s i (w.val ⟨s, hs⟩) ∈ holFields E Y := by
  have h : JointHol B E ((P.directImage E Y).read w.val i.val) s :=
    w.property i.val s hs i.property
  have hm := fiberSlice h
  rw [(P.directImage E Y).read_on w.val (i := i.val) hs i.property] at hm
  exact hm

def collectRaw (A : HolAction H E G Y) {U : Set S} (w : (P.directImage E Y).obj U) :
    Raw (P.associatedFamily E Y (effectivePush A)) U :=
  fun s =>
    ⟨fun i => ⟨P.verticalCoord E Y s.val i (w.val s),
      P.coordinate_mem w s.val s.property i⟩, by
      intro i j
      apply Subtype.ext
      unfold effTr
      rw [effectivePush_val]
      exact P.verticalCoord_change E Y i j (w.val s)⟩

def distributeAt (A : HolAction H E G Y) {s : S}
    (v : P.associatedFamily E Y (effectivePush A) s) : P.verticalFamily E Y s :=
  fun x => ⟨fun i => (v.val i).val (x.val i), by
    intro i j
    change (v.val i).val (x.val i) =
      actDeriv E (P.tr i j) (x.val j) ((v.val j).val (x.val j))
    rw [v.property i j, x.property i j]
    exact effectivePush_formula A (P.tr i j) (v.val j) (x.val j)⟩

theorem distribute_value (A : HolAction H E G Y) {s : S}
    (v : P.associatedFamily E Y (effectivePush A) s) (i : P.Index s) :
    P.verticalCoord E Y s i (P.distributeAt A v) = (v.val i).val := by
  funext y
  exact congrArg (v.val i).val ((P.fiberChart Y i).apply_symm_apply y)

def distributeRaw (A : HolAction H E G Y) {U : Set S}
    (v : Raw (P.associatedFamily E Y (effectivePush A)) U) :
    Raw (P.verticalFamily E Y) U := fun s => P.distributeAt A (v s)

theorem collect_read (A : HolAction H E G Y) {U : Set S}
    (w : (P.directImage E Y).obj U) (i : ι) :
    (fun t => ((P.associatedSections E Y (effectivePush A)).read
      (P.collectRaw A w) i t).val) = (P.directImage E Y).read w.val i := by
  funext s
  by_cases h : s ∈ U ∧ s ∈ P.dom i
  · rw [(P.associatedSections E Y (effectivePush A)).read_on (P.collectRaw A w)
        (i := i) h.1 h.2,
        (P.directImage E Y).read_on w.val (i := i) h.1 h.2]
    <;> rfl
  · rw [(P.associatedSections E Y (effectivePush A)).read_off (P.collectRaw A w)
        (i := i) (s := s) h,
        (P.directImage E Y).read_off w.val (i := i) (s := s) h]
    <;> rfl

theorem distribute_read (A : HolAction H E G Y) {U : Set S}
    (v : Raw (P.associatedFamily E Y (effectivePush A)) U) (i : ι) :
    (P.directImage E Y).read (P.distributeRaw A v) i =
      (fun t => ((P.associatedSections E Y (effectivePush A)).read v i t).val) := by
  funext s
  by_cases h : s ∈ U ∧ s ∈ P.dom i
  · rw [(P.directImage E Y).read_on (P.distributeRaw A v) (i := i) h.1 h.2,
        (P.associatedSections E Y (effectivePush A)).read_on v (i := i) h.1 h.2]
    exact P.distribute_value A (v ⟨s, h.1⟩) ⟨i, h.2⟩
  · rw [(P.directImage E Y).read_off (P.distributeRaw A v) (i := i) (s := s) h,
        (P.associatedSections E Y (effectivePush A)).read_off v (i := i) (s := s) h]
    <;> rfl

variable [FiniteDimensional ℂ (holFields E Y)]

/-- The descended transitions preserve holomorphicity for a varying input
    field. The original G-valued transition provides a holomorphic lift. -/
theorem regularTransition (r : Samples E Y) (A : HolAction H E G Y)
    (i j : ι) (s : S) (hi : s ∈ P.dom i) (hj : s ∈ P.dom j)
    (v : S → ↥(holFields E Y)) (hv : VectorHol B v s) :
    VectorHol B (fun t => effectivePush A (P.effTr Y i j t) (v t)) s := by
  intro L
  let T : B → Module.Dual ℂ (holFields E Y) := fun z =>
    L.comp (effectivePush A (P.effTr Y i j ((chartAt B s).symm z))).toLinearMap
  refine holApply (fun z => v ((chartAt B s).symm z)) T (origin B s) hv ?_
  intro Z
  exact scalar_comp (w := fun g => L (effectivePush A (toEffective G Y g) Z))
    (P.hol i j s hi hj) (action_regular r A (P.g i j s) Z L)

def collect (r : Samples E Y) (A : HolAction H E G Y) {U : Set S}
    (w : (P.directImage E Y).obj U) : (P.associatedSections E Y (effectivePush A)).obj U :=
  ⟨P.collectRaw A w, by
    intro i s hs hi
    change VectorHol B ((P.associatedSections E Y (effectivePush A)).read
      (P.collectRaw A w) i) s
    apply vector_of_joint r
    rw [P.collect_read A w i]
    exact w.property i s hs hi⟩

def distribute (A : HolAction H E G Y) {U : Set S}
    (v : (P.associatedSections E Y (effectivePush A)).obj U) : (P.directImage E Y).obj U :=
  ⟨P.distributeRaw A v.val, by
    intro i s hs hi
    change JointHol B E ((P.directImage E Y).read (P.distributeRaw A v.val) i) s
    rw [P.distribute_read A v.val i]
    exact joint_of_vector (B := B)
      (v := (P.associatedSections E Y (effectivePush A)).read v.val i)
      (s := s) (v.property i s hs hi)⟩

def openEquiv (r : Samples E Y) (A : HolAction H E G Y) (U : Set S) :
    ↥((P.directImage E Y).obj U) ≃ₗ[ℂ] ↥((P.associatedSections E Y (effectivePush A)).obj U) where
  toFun w := P.collect r A w
  invFun v := P.distribute A v
  left_inv := by
    intro w
    apply Subtype.ext
    funext s x
    apply Subtype.ext
    funext i
    exact P.verticalCoord_at E Y i (w.val s) x
  right_inv := by
    intro v
    apply Subtype.ext
    funext s
    apply Subtype.ext
    funext i
    exact Subtype.ext (P.distribute_value A (v.val s) i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def identification (r : Samples E Y) (A : HolAction H E G Y) :
    SectionIso (P.directImage E Y) (P.associatedSections E Y (effectivePush A)) where
  iso := P.openEquiv r A
  natural := by intros; rfl
  overFunctions := by intros; rfl

end Descent
end Principal

/-- Finite covector evaluations give coordinates on H⁰(Y,TY), identify the
    holomorphic fields in every product chart, and identify the direct-image
    sheaf with the associated sheaf for the effective pushforward action.
    The last equality specifies the isomorphism in each principal chart. -/
theorem holomorphicVerticalDirectImage
    {B H E S G Y ι : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace S] [ChartedSpace B S] [Group G]
    [TopologicalSpace G] [ChartedSpace H G] [TopologicalSpace Y] [ChartedSpace E Y]
    [MulAction G Y] [FiniteDimensional ℂ (holFields E Y)]
    (P : Principal B H S G ι) (A : HolAction H E G Y) :
    ∃ r : Samples E Y,
      (∃ l : (k : Fin (Module.finrank ℂ (holFields E Y))) →
          Module.Dual ℂ (TangentSpace 𝓘(ℂ,E) (r.point k)),
        ∀ (Z : holFields E Y) k, r.coords Z k = l k (Z.val (r.point k))) ∧
      (∀ (v : S → ↥(holFields E Y)) (s : S), VectorHol B v s ↔
        ContDiffAt ℂ ∞ (fun z => r.coords (v ((chartAt B s).symm z))) (origin B s)) ∧
      (∀ U : Set S, IsOpen U →
        ∃ e : ↥(chartSections (jointRule B S E Y) U) ≃ₗ[ℂ]
            ↥(chartSections (vectorRule B S (holFields E Y)) U),
          ∀ (w : chartSections (jointRule B S E Y) U) (s : S),
            ((e w).val s).val = w.val s ∧
            ∀ k, r.coords ((e w).val s) k = r.cov k (w.val s (r.point k))) ∧
      ∃ ρ : EffRep G E Y,
        (∀ (g : G) (Z : holFields E Y) (y : Y),
          (ρ (toEffective G Y g) Z).val (g • y) = actDeriv E g y (Z.val y)) ∧
        (∀ (g : G) (Z : holFields E Y),
          VectorHol H (fun k => ρ (toEffective G Y k) Z) g) ∧
        (∀ (i j : ι) (s : S), s ∈ P.dom i → s ∈ P.dom j →
          ∀ v : S → ↥(holFields E Y), VectorHol B v s →
            VectorHol B (fun t => ρ (P.effTr Y i j t) (v t)) s) ∧
        (P.directImage E Y).Glues ∧ (P.associatedSections E Y ρ).Glues ∧
        ∃ Φ : SectionIso (P.directImage E Y) (P.associatedSections E Y ρ),
          ∀ (U : Set S) (w : (P.directImage E Y).obj U) (i : ι),
            (fun t => ((P.associatedSections E Y ρ).read (Φ.iso U w).val i t).val) =
              (P.directImage E Y).read w.val i := by
  obtain ⟨r⟩ := samples_exist E Y
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun k => (r.cov k).toLinearMap, fun Z k => r.formula Z k⟩
  · intro v s
    exact vector_iff_coords (B := B) r v s
  · intro U _
    refine ⟨chartIdentification B S r U, ?_⟩
    intro w s
    refine ⟨rfl, ?_⟩
    intro k
    exact r.formula ((chartIdentification B S r U w).val s) k
  · refine ⟨effectivePush A, effectivePush_formula A, action_regular r A,
      P.regularTransition r A, (P.directImage E Y).glues,
      (P.associatedSections E Y (effectivePush A)).glues, P.identification r A, ?_⟩
    intro U w i
    exact P.collect_read A w i

end NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
end