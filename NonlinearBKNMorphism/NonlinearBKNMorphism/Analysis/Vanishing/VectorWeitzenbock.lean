import NonlinearBKNMorphism.Analysis.ChernLu.ChernGluing
import NonlinearBKNMorphism.Analysis.Vanishing.Hermitian

/-!
# The vector-bundle Weitzenböck formula

In a unitary gauge the Chern connection is represented by a skew-Hermitian
one-form. Its curvature is computed on constant coordinate directions.
The sign in the mean curvature is fixed by the convention ω(v,iv) = 1
on a unitary basis vector.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector

open Filter Topology Complex ChernLu
open scoped RealInnerProductSpace

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] {n : ℕ}

local instance realSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

abbrev OneForm (E W : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] := E → E →L[ℝ] W →L[ℝ] W

def component (A : OneForm E W) (v : E) (x : E) := A x v

/-- Metric compatibility in a local unitary frame. -/
structure UnitaryOn (A : OneForm E W) (U : Set E) : Prop where
  diff : ∀ x ∈ U, ∀ v, DifferentiableAt ℝ (component A v) x
  skew : ∀ x ∈ U, ∀ v a b, inner ℂ (A x v a) b + inner ℂ a (A x v b) = 0

/-- The covariant differential of a local section. -/
def differential (A : OneForm E W) (f : E → W) (x : E) : E →L[ℝ] W :=
  fderiv ℝ f x + (A x).flip (f x)

/-- The vanishing of the (0,1)-part of the covariant differential. -/
def HolomorphicOn (A : OneForm E W) (f : E → W) (U : Set E) : Prop :=
  ∀ x ∈ U, ∀ v, differential A f x (I • v) = I • differential A f x v

/-- The endomorphism dA + A ∧ A evaluated on constant coordinate fields. -/
def curvature (A : OneForm E W) (x v w : E) : W →L[ℝ] W :=
  fderiv ℝ (component A w) x v - fderiv ℝ (component A v) x w +
    (A x v ∘L A x w) - (A x w ∘L A x v)

/-- The endomorphism −iΛF in a unitary base frame. -/
def mean (A : OneForm E W) (x : E) (e : Module.Basis (Fin n) ℂ E) : W →L[ℝ] W :=
  ∑ i, (-I) • curvature A x (e i) (I • e i)

variable {A : OneForm E W} {U : Set E} {x : E} {f : E → W}

theorem UnitaryOn.atPoint (h : UnitaryOn A U) (ho : IsOpen U) (hx : x ∈ U) (v : E) :
    UnitaryAt (component A v) x :=
  Chern.unitary_of_skew (h.diff x hx v) (by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact h.skew y hy v)

theorem UnitaryOn.skew_derivative (h : UnitaryOn A U) (ho : IsOpen U) (hx : x ∈ U)
    (v w : E) (a b : W) :
    inner ℂ (fderiv ℝ (component A w) x v a) b +
      inner ℂ a (fderiv ℝ (component A w) x v b) = 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using! ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hd (z : W) : HasDerivAt (fun t : ℝ => A (x + t • v) w z)
      (fderiv ℝ (component A w) x v z) 0 := by
    have hd := (h.diff x hx w).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    simpa [Function.comp_def, component] using
      hd.clm_apply (hasDerivAt_const (0 : ℝ) z)
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using hl.continuousAt.tendsto
  have hs : (fun t : ℝ => inner ℂ (A (x + t • v) w a) b +
      inner ℂ a (A (x + t • v) w b)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [ht.eventually (ho.mem_nhds hx)] with t ht
    exact h.skew _ ht w a b
  have d := ((hd a).inner ℂ (hasDerivAt_const (0 : ℝ) b)).add
    ((hasDerivAt_const (0 : ℝ) a).inner ℂ (hd b))
  simpa using d.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hs)

theorem UnitaryOn.curvature_skew (h : UnitaryOn A U) (ho : IsOpen U) (hx : x ∈ U)
    (v w : E) (a b : W) :
    inner ℂ (curvature A x v w a) b + inner ℂ a (curvature A x v w b) = 0 := by
  simp only [curvature, _root_.sub_apply, _root_.add_apply,
    ContinuousLinearMap.comp_apply, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right]
  linear_combination h.skew_derivative ho hx v w a b - h.skew_derivative ho hx w v a b +
    h.skew x hx v (A x w a) b - h.skew x hx w (A x v a) b +
    h.skew x hx v a (A x w b) - h.skew x hx w a (A x v b)

theorem UnitaryOn.mean_symmetric (h : UnitaryOn A U) (ho : IsOpen U) (hx : x ∈ U)
    (e : Module.Basis (Fin n) ℂ E) (a b : W) :
    ⟪mean A x e a,b⟫ = ⟪a,mean A x e b⟫ := by
  rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ]
  congr 1
  simp only [mean, _root_.sum_apply, _root_.smul_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [inner_smul_left,inner_smul_right,map_neg,conj_I]
  linear_combination I * h.curvature_skew ho hx (e i) (I • e i) a b

set_option maxHeartbeats 950000 in
/-- The pointwise identity in Remark 3.11. -/
theorem weitzenbock (h : UnitaryOn A U) (ho : IsOpen U) (hx : x ∈ U)
    (hf : ContDiffAt ℝ 2 f x) (hh : HolomorphicOn A f U)
    (e : Module.Basis (Fin n) ℂ E) :
    laplacian (fun y => ‖f y‖ ^ 2) x e =
      2 * (∑ i, ‖differential A f x (e i)‖ ^ 2) + ⟪mean A x e (f x),f x⟫ := by
  simp only [laplacian,mean,_root_.sum_apply,_root_.smul_apply,sum_inner,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have cr : cov (component A (I • e i)) (I • e i) f =ᶠ[𝓝 x] I • cov (component A (e i)) (e i) f := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact hh y hy (e i)
  rw [levi, add_comm (second _ _ _)]
  exact bochner_plane hf (h.atPoint ho hx (e i)) (h.atPoint ho hx (I • e i)) cr


/-- A zero of a nonnegative symmetric quadratic form lies in the kernel. -/
theorem kernel_of_zero (T : W →L[ℝ] W) (hs : ∀ a b, ⟪T a,b⟫ = ⟪a,T b⟫)
    (hp : ∀ z, 0 ≤ ⟪T z,z⟫) (z : W) (hz : ⟪T z,z⟫ = 0) : T z = 0 := by
  let γ : ℝ → W := fun t => z + t • T z
  have hg : HasDerivAt γ (T z) 0 := by
    simpa [γ] using! ((hasDerivAt_id' (0 : ℝ)).smul_const (T z)).const_add z
  have hm : IsLocalMin (fun t => ⟪T (γ t),γ t⟫) 0 := by
    refine Eventually.of_forall fun t => ?_
    simpa [γ,hz] using hp (γ t)
  have hd := (T.hasFDerivAt.comp_hasDerivAt 0 hg).inner ℝ hg
  have h0 := hm.hasDerivAt_eq_zero hd
  simp only [Function.comp_apply,γ,zero_smul,add_zero,hs (T z) z] at h0
  exact inner_self_eq_zero.mp (show ⟪T z,T z⟫ = 0 by linarith)

/-- If the covariant derivative is complex linear, its squared norm can
be tested on a complex basis. -/
theorem differential_zero (hh : HolomorphicOn A f U) (hx : x ∈ U)
    (e : Module.Basis (Fin n) ℂ E) (hz : (∑ i, ‖differential A f x (e i)‖ ^ 2) = 0) :
    differential A f x = 0 := by
  have hi (i : Fin n) : differential A f x (e i) = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hz i
      (Finset.mem_univ i)
    simpa using h
  have hc (a : ℂ) (i : Fin n) : differential A f x (a • e i) = 0 := by
    rw [← Complex.re_add_im a,add_smul,mul_smul,← Complex.coe_algebraMap]
    simp only [IsScalarTower.algebraMap_smul, map_add, map_smul, hh x hx,hi,
      smul_zero, add_zero]
  apply ContinuousLinearMap.ext
  intro v
  rw [← e.sum_repr v,map_sum]
  simp only [hc,Finset.sum_const_zero,_root_.zero_apply]

end NonlinearBKNMorphism.Vanishing.Vector
