import NonlinearBKNMorphism.Analysis.ChernLu.CartanTensor
import NonlinearBKNMorphism.Analysis.ChernLu.SemisimpleToledo

/-!
# A symmetric Lie triple system from a Cartan decomposition

The splitting identifies the tangent space of the quotient with the
orthogonal complement of the stabilizer for an invariant form B.
The equation for the closed form on the quotient implies that the
stabilizer acts complex linearly. We derive the curvature operator
from the group bracket and compute the sectional curvatures with B.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Schwarz Coupling.Global Coupling.Associated Semisimple
open scoped Manifold ContDiff InnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

variable {G E V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Cartan splitting with the factor-scaled invariant form, in the
metric at the identity coset. The projection is the orbit derivative. -/
structure CartanPair (G : Type*) [Group G] [TopologicalSpace G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G] (p : E →L[ℝ] V) where
  i : V →L[ℝ] E
  right : ∀ v, p (i v) = v
  B : E →L[ℝ] E →L[ℝ] ℝ
  symmetric : ∀ a b, B a b = B b a
  invariant : ∀ g : G, ∀ a b, B (adjoint E g a) (adjoint E g b) = B a b
  metric : ∀ x y, B (i x) y = ⟪x,p y⟫_ℝ
  negative : ∀ a, p a = 0 → a ≠ 0 → B a a < 0
  odd : ∀ x y, p (bracket G E (i x) (i y)) = 0

namespace CartanPair

variable {p : E →L[ℝ] V} (A : CartanPair G p)

local notation "L" => Semisimple.bracket G E
local notation "J" => Complex.I

/-- The invariant two-form satisfies the cocycle identity. -/
def Closed (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] (p : E →L[ℝ] V) : Prop :=
  ∀ a b c, ⟪J • p (bracket G E a b),p c⟫_ℝ +
    ⟪J • p (bracket G E b c),p a⟫_ℝ + ⟪J • p (bracket G E c a),p b⟫_ℝ = 0

theorem anti_bracket (a b : E) : L a b = -L b a := by
  rw [bracket_apply,bracket_apply,commutator_swap a b]

theorem infinitesimal (a b d : E) :
    A.B b (L a d) + A.B (L a b) d = 0 := by
  let c := chartAt E (1:G)
  let p₀ := c 1
  let f := fun (u z : E) => adjoint E (c.symm z) u
  have hu : (1:G) ∈ c.source := mem_chart_source _ _
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm p₀ :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (x := (1:G))).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hu))
  have h₀ (u : E) : f u p₀ = u := by
    unfold f p₀
    rw [c.left_inv hu,adjoint_one_apply]
  have hf (u : E) : DifferentiableAt ℝ (f u) p₀ := by
    have h := ((smooth_adjoint_apply (K := G) u) (c.symm p₀)).comp p₀ hc
    exact (contMDiffAt_iff_contDiffAt.mp h).differentiableAt (by simp)
  have hd (u : E) : fderiv ℝ (f u) p₀ a = L a u := by
    rw [bracket_apply]
    exact coord_deriv ((smooth_adjoint_apply (K := G) u).mdifferentiable (by simp) 1) a
  have he : (fun z => A.B (f b z) (f d z)) = fun _ => A.B b d :=
    funext fun z => A.invariant (c.symm z) b d
  have hp := (A.B.hasFDerivAt.comp p₀ (hf b).hasFDerivAt).clm_apply (hf d).hasFDerivAt
  have h : fderiv ℝ (fun z => A.B (f b z) (f d z)) p₀ a =
      A.B (f b p₀) (fderiv ℝ (f d) p₀ a) + A.B (fderiv ℝ (f b) p₀ a) (f d p₀) :=
    DFunLike.congr_fun hp.fderiv a
  rw [he,h₀,h₀,hd,hd] at h
  simpa using h.symm

theorem assoc (a b c : E) : A.B (L a b) c = A.B a (L b c) := by
  have h := A.infinitesimal b a c
  rw [anti_bracket b a,map_neg,neg_apply] at h
  linarith

variable (hd : Closed G p)

include A hd in
theorem vertical {a b : E} (ha : p a = 0) (hb : p b = 0) : p (L a b) = 0 := by
  have hh := hd a b (A.i (J • p (L a b)))
  rw [ha,hb,A.right,inner_zero_right,inner_zero_right,add_zero,add_zero] at hh
  exact (smul_eq_zero.mp (inner_self_eq_zero.mp hh)).resolve_left Complex.I_ne_zero

include hd in
theorem even {a : E} (ha : p a = 0) (x : V) :
    A.i (p (L a (A.i x))) = L a (A.i x) := by
  let d := L a (A.i x)
  let z := A.i (p d) - d
  have hz : p z = 0 := by rw [show z = A.i (p d) - d from rfl,map_sub,A.right,sub_self]
  by_contra h
  have hn := A.negative z hz (sub_ne_zero.mpr h)
  have h₀ : A.B d z = 0 := by
    have h₁ := A.infinitesimal a (A.i x) z
    rw [A.metric,A.vertical hd ha hz,inner_zero_right,zero_add] at h₁
    exact h₁
  have h₁ : A.B z z = 0 := by
    change A.B (A.i (p d) - d) z = 0
    rw [map_sub A.B,sub_apply,h₀,A.metric,hz,inner_zero_right,sub_zero]
  exact hn.ne h₁

theorem skew_action (a : E) (x y : V) :
    ⟪x,p (L a (A.i y))⟫_ℝ + ⟪p (L a (A.i x)),y⟫_ℝ = 0 := by
  rw [← A.metric,real_inner_comm y,← A.metric,A.symmetric (A.i y)]
  exact A.infinitesimal a (A.i x) (A.i y)

include hd in
theorem hol_action {a : E} (ha : p a = 0) (x : V) :
    p (L a (A.i (J • x))) = J • p (L a (A.i x)) := by
  apply ext_inner_right ℝ
  intro y
  have h := hd a (A.i x) (A.i y)
  rw [ha,A.right,A.right,inner_zero_right,add_zero,anti_bracket (A.i y) a,map_neg,
    smul_neg,inner_neg_left,SymmetricCurvature.rotate_left (p (L a (A.i y))),
    real_inner_comm (J • x)] at h
  linarith [A.skew_action a (J • x) y]

variable [FiniteDimensional ℂ V]

private def action : E →L[ℝ] V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => p.comp ((L a).comp A.i)
    map_add' := by
      intro a b
      ext x
      simp [map_add]
    map_smul' := by
      intro r a
      ext x
      simp [map_smul] }

/-- Real curvature operator in the compact sign convention. -/
def op : V →L[ℝ] V →L[ℝ] V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => A.action.comp ((L (A.i x)).comp A.i)
    map_add' := by
      intro a b
      ext y z
      simp [map_add]
    map_smul' := by
      intro r a
      ext y z
      simp [map_smul] }

theorem op_apply (a b c : V) : A.op a b c = p (L (L (A.i a) (A.i b)) (A.i c)) := rfl

theorem anti (a b : V) : A.op a b = -A.op b a := by
  ext x
  rw [neg_apply,A.op_apply,A.op_apply,anti_bracket (A.i a) (A.i b),map_neg,neg_apply,map_neg]

theorem jacobi (a b c : V) : A.op a b c = A.op a c b - A.op b c a := by
  rw [A.op_apply,A.op_apply,A.op_apply,anti_bracket (L (A.i a) (A.i c)),
    anti_bracket (L (A.i b) (A.i c)),bracket_jacobi G E (A.i a)]
  simp only [map_neg,map_add]
  abel

include hd in
theorem complex (a b c : V) : A.op a b (J • c) = J • A.op a b c :=
  A.hol_action hd (A.odd a b) c

omit [FiniteDimensional ℂ V] in
private theorem real_inner (x y : V) : (⟪x,y⟫_ℂ).re = ⟪x,y⟫_ℝ :=
  (real_inner_eq_re_inner ℂ _ _).symm

theorem skew (a b x y : V) : (⟪x,A.op a b y⟫_ℂ + ⟪A.op a b x,y⟫_ℂ).re = 0 := by
  rw [Complex.add_re,real_inner,real_inner]
  exact A.skew_action (L (A.i a) (A.i b)) x y

include hd in
theorem parallel (a b x y z : V) : A.op a b (A.op x y z) =
    A.op (A.op a b x) y z + A.op x (A.op a b y) z + A.op x y (A.op a b z) := by
  simp only [A.op_apply,A.even hd (A.odd _ _)]
  rw [bracket_jacobi,bracket_jacobi G E (L (A.i a) (A.i b)) (A.i x)]
  simp only [map_add,add_apply]

theorem pairing (a b x y : V) :
    ⟪A.op a b x,y⟫_ℝ = A.B (L (A.i a) (A.i b)) (L (A.i x) (A.i y)) := by
  rw [A.op_apply,real_inner_comm,← A.metric,A.symmetric,A.assoc]

theorem flat (x y : V) (h : (⟪y,A.op x y x⟫_ℂ).re = 0) : A.op x y = 0 := by
  rw [real_inner,real_inner_comm,A.pairing] at h
  have hh : L (A.i x) (A.i y) = 0 := by
    by_contra hn
    exact (A.negative _ (A.odd x y) hn).ne h
  ext z
  rw [A.op_apply,hh,map_zero,zero_apply,map_zero,zero_apply]

def tensor (hd : Closed G p) : KahlerTensor V :=
  cartanTensor A.op A.anti A.jacobi (A.complex hd) A.skew

def curvature (hd : Closed G p) : SymmetricCurvature (A.tensor hd) where
  op := A.op
  tensor := cartanTensor_tensor A.op A.anti A.jacobi (A.complex hd) A.skew
  skew := A.skew
  parallel := A.parallel hd
  flat := A.flat

theorem sectional (a b : V) :
    ⟪A.op a b b,a⟫_ℝ = -A.B (L (A.i a) (A.i b)) (L (A.i a) (A.i b)) := by
  rw [A.pairing,anti_bracket (A.i b) (A.i a),map_neg]

theorem nonpositive : (A.curvature hd).Nonpositive := by
  intro a b
  change 0 ≤ ⟪A.op a b b,a⟫_ℝ
  rw [A.sectional,neg_nonneg]
  by_cases h : L (A.i a) (A.i b) = 0
  · rw [h,map_zero]
  exact (A.negative _ (A.odd _ _) h).le

theorem holomorphic (v : V) :
    2 * (A.tensor hd).K v v =
      -A.B (L (A.i (J • v)) (A.i v)) (L (A.i (J • v)) (A.i v)) := by
  rw [← (A.curvature hd).holomorphic,real_inner,real_inner_comm]
  exact A.sectional _ _

end CartanPair
end NonlinearBKNMorphism.ChernLu.Normal
