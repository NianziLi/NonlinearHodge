import NonlinearBKNMorphism.Analysis.Vanishing.VectorGram
import NonlinearBKNMorphism.Analysis.Vanishing.VectorLinearEnergy
import NonlinearBKNMorphism.Geometry.Subfibrations.LeviForm

/-!
# The potential form in the full holomorphic bundle chart

Differentiation of the tautological vector using the pulled-back Chern
connection computes the Levi form of its squared norm in two arbitrary
directions, including vertical directions and mixed pairs.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector

open Filter Topology Complex ChernLu
open scoped RealInnerProductSpace ContDiff

variable {E W S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [TopologicalSpace S]
    {V : S → Type*} [∀ s, NormedAddCommGroup (V s)] [∀ s, InnerProductSpace ℂ (V s)]
    {c : OpenPartialHomeomorph S E} [FiniteDimensional ℂ W]

local instance totalReal (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] :
    InnerProductSpace ℝ W := InnerProductSpace.rclikeToReal ℂ W
local instance totalComplete : CompleteSpace W := FiniteDimensional.completeSpace ℂ W

namespace MetricFrame

variable (F : MetricFrame W V c)

local notation "A" => Metric.connection (J F)
local notation "T" => E × W

def tautological (p : T) := F.J p.1 p.2

def pulled (v : T) (p : T) : W →L[ℝ] W := A p.1 v.1

def vertical (p v : T) : W := cov (F.pulled v) v F.tautological p

/-- The form i∂∂̄ of the norm potential, in a holomorphic frame. -/
def omega (p : T) := (1/2 : ℝ) • Subfibrations.levi (potential F.J) p

variable {p : E × W} (hp : p.1 ∈ c.target)

include hp in
theorem tautological_smooth : ContDiffAt ℝ ∞ F.tautological p :=
  ((Metric.real_smooth _ (F.matrix_regular p.1 hp)).comp p
    (contDiffAt_fst (p := p))).clm_apply (contDiffAt_snd (p := p))

include hp in
theorem vertical_apply (v : T) :
    F.vertical p v = Chern.column F.J (fun u a => A p.1 u a) p.1 v.1 p.2 + F.J p.1 v.2 := by
  have hd := (Metric.real_smooth _ (F.matrix_regular p.1 hp)).differentiableAt (by simp)
  have h := (hd.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ))).clm_apply
    (hasFDerivAt_snd (𝕜 := ℝ))
  unfold vertical cov tautological
  change fderiv ℝ (fun z : T => (Chern.realMatrix F.J ∘ Prod.fst) z z.2) p v + _ = _
  rw [h.fderiv]
  change (F.J p.1 v.2 + fderiv ℝ (Chern.realMatrix F.J) p.1 v.1 p.2) +
    A p.1 v.1 (F.J p.1 p.2) = _
  unfold Chern.column
  abel

include hp in
theorem vertical_I (v : T) : F.vertical p (I • v) = I • F.vertical p v := by
  have h := Metric.chern F.J ((F.matrix_regular p.1 hp).differentiableAt (by simp))
  rw [F.vertical_apply hp,F.vertical_apply hp,smul_add]
  simp only [Prod.smul_fst,Prod.smul_snd,h.hol,map_smul]

include hp in
theorem d_potential_I (v : T) :
    fderiv ℝ (potential F.J) p (I • v) = -2 * ⟪I • F.tautological p,F.vertical p v⟫ := by
  have h := Metric.chern F.J ((F.matrix_regular p.1 hp).differentiableAt (by simp))
  change fderiv ℝ (potential F.J) (p.1,p.2) ((I • v).1,(I • v).2) = _
  rw [potential_derivative h,← F.vertical_apply hp,F.vertical_I hp]
  unfold tautological
  rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,inner_smul_left,inner_smul_right]
  simp

include hp in
theorem pulled_unitary (v : T) : UnitaryAt (F.pulled v) p := by
  have h₁ := Metric.smooth _ (F.matrix_regular p.1 hp)
  apply Chern.unitary_of_skew
  · exact ((h₁.comp p (contDiffAt_fst (p := p))).clm_apply
      (contDiffAt_const (c := v.1))).differentiableAt (by simp)
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds hp)]
    with y hy
  exact (Metric.chern F.J ((F.matrix_regular _ hy).differentiableAt (by simp))).metric _

include hp in
theorem pulled_curv (v w : T) (a : W) :
    curv (F.pulled v) (F.pulled w) v w p a = curvature A p.1 v.1 w.1 a := by
  have hd (u t : T) : fderiv ℝ (F.pulled t) p u =
      fderiv ℝ (component A t.1) p.1 u.1 := by
    have h : DifferentiableAt ℝ (component A t.1) p.1 :=
      ((Metric.smooth _ (F.matrix_regular _ hp)).clm_apply
        (contDiffAt_const (c := t.1))).differentiableAt (by simp)
    exact DFunLike.congr_fun (h.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ))).fderiv u
  rw [curv,hd,hd]
  rfl

include hp in
private theorem pair_derivative (v w : T) :
    fderiv ℝ (fun q => ⟪I • F.tautological q,F.vertical q w⟫) p v =
      ⟪I • F.tautological p,cov (F.pulled v) v (cov (F.pulled w) w F.tautological) p⟫ +
        ⟪I • F.vertical p v,F.vertical p w⟫ := by
  have hf := F.tautological_smooth hp
  have hd := hf.differentiableAt (by simp)
  have hw : DifferentiableAt ℝ (cov (F.pulled w) w F.tautological) p :=
    (((hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const w)).add ((F.pulled_unitary hp w).deriv.clm_apply hd)
  change fderiv ℝ (fun y => ⟪(I • F.tautological) y,cov (F.pulled w) w F.tautological y⟫) p v = _
  rw [fderiv_inner_apply ℝ (hd.const_smul I) hw, fderiv_const_smul_field]
  let g := cov (F.pulled w) w F.tautological
  change ⟪I • F.tautological p,fderiv ℝ g p v⟫ + ⟪I • fderiv ℝ F.tautological p v,g p⟫ =
    ⟪I • F.tautological p,fderiv ℝ g p v + F.pulled v p (g p)⟫ +
    ⟪I • (fderiv ℝ F.tautological p v + F.pulled v p (F.tautological p)),g p⟫
  rw [smul_add,inner_add_left,inner_add_right,← (F.pulled_unitary hp v).complex]
  linarith only [(F.pulled_unitary hp v).skew.self_of_nhds (I • F.tautological p) (g p)]

include hp in
private theorem hessian_I (v w : T) :
    fderiv ℝ (fderiv ℝ (potential F.J)) p v (I • w) =
      -2 * fderiv ℝ (fun q => ⟪I • F.tautological q,F.vertical q w⟫) p v := by
  have h : ContDiffAt ℝ ∞ (potential F.J) p := (F.tautological_smooth hp).norm_sq ℂ
  have hd := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hg : (fun q => fderiv ℝ (potential F.J) q (I • w)) =ᶠ[𝓝 p]
      (-2 : ℝ) • (fun q => ⟪I • F.tautological q,F.vertical q w⟫) := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds hp)]
      with q hq using F.d_potential_I hq w
  have he := hg.fderiv_eq (𝕜 := ℝ)
  rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const (I • w) p)).fderiv,
    fderiv_const_smul_field] at he
  simpa using DFunLike.congr_fun he v

include hp in
/-- Horizontal and vertical parts of the full potential form. -/
theorem omega_apply (v w : T) :
    F.omega p ![v,w] =
      2 * ⟪I • F.vertical p v,F.vertical p w⟫ +
        ⟪(-I) • curvature A p.1 v.1 w.1 (F.tautological p),F.tautological p⟫ := by
  have hf := F.tautological_smooth hp
  have h : ContDiffAt ℝ ∞ (potential F.J) p := hf.norm_sq ℂ
  have hi (a b : W) : ⟪I • a,b⟫ = -⟪I • b,a⟫ := by
    rw [real_inner_comm a (I • b),real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,
      inner_smul_left,inner_smul_right]
    simp
  have hc := cov_commutator (hf.of_le (show 2 ≤ ∞ by simp))
    (F.pulled_unitary hp v).deriv (F.pulled_unitary hp w).deriv v w
  rw [F.pulled_curv hp] at hc
  rw [omega, ContinuousAlternatingMap.smul_apply,smul_eq_mul,Subfibrations.levi_apply h,
    F.hessian_I hp,F.hessian_I hp,F.pair_derivative hp,F.pair_derivative hp,
    hi (F.vertical p w),neg_smul,inner_neg_left,hi (curvature _ _ _ _ _),
    ← hc,inner_sub_right]
  ring

end MetricFrame

end NonlinearBKNMorphism.Vanishing.Vector
