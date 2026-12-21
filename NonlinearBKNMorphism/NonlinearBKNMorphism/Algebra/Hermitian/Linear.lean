import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The vertical tangent and normal space of a graph

Li–Sheng, §6, `lem:graph_subfib` (ii)–(iv).  In the product splitting the
normal quotient is identified with the second factor by a *linear*
equivalence.  Its metric is calculated using orthogonal representatives.
-/

noncomputable section

namespace NonlinearBKNMorphism.Graphs

section Quotient
variable {𝕜 E F : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] (A : E →ₗ[𝕜] F)

/-- The differential of a graph in the product splitting. -/
def graphLift : E →ₗ[𝕜] E × F := LinearMap.id.prod A

theorem graphLift_injective : Function.Injective (graphLift A) := by
  intro u v h
  exact congrArg Prod.fst h

theorem graphLift_range : LinearMap.range (graphLift A) = A.graph :=
  A.graph_eq_range_prod.symm

/-- In coordinates, the normal projection of a pair is its second
component minus the differential applied to its first component. -/
def normalProjection : E × F →ₗ[𝕜] F :=
  LinearMap.snd 𝕜 E F - A.comp (LinearMap.fst 𝕜 E F)

@[simp] theorem normalProjection_apply (p : E × F) :
    normalProjection A p = p.2 - A p.1 := rfl

theorem normalProjection_surjective : Function.Surjective (normalProjection A) := by
  intro y
  exact ⟨(0,y), by simp⟩

theorem ker_normalProjection : LinearMap.ker (normalProjection A) = A.graph := by
  ext p
  rw [LinearMap.mem_ker, normalProjection_apply, sub_eq_zero, LinearMap.mem_graph_iff]

/-- The canonical identification of the quotient with the second factor. -/
def normalEquiv : ((E × F) ⧸ A.graph) ≃ₗ[𝕜] F :=
  (Submodule.quotEquivOfEq _ _ (ker_normalProjection A).symm).trans
    ((normalProjection A).quotKerEquivOfSurjective (normalProjection_surjective A))

@[simp] theorem normalEquiv_mk (p : E × F) :
    normalEquiv A (Submodule.Quotient.mk p) = p.2 - A p.1 := by
  simp [normalEquiv, Submodule.quotEquivOfEq_mk]

end Quotient

section Metric

open scoped InnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (A : E →ₗ[ℂ] F)

/-- The direct sum metric in the product splitting. -/
def sumMetric (p q : E × F) : ℂ := ⟪p.1,q.1⟫_ℂ + ⟪p.2,q.2⟫_ℂ

theorem mem_orthogonal_iff (p : E × F) :
    (∀ q ∈ A.graph, sumMetric p q = 0) ↔ p.1 = -(LinearMap.adjoint A p.2) := by
  constructor
  · intro hp
    have h (x : E) : ⟪p.1 + LinearMap.adjoint A p.2, x⟫_ℂ = 0 := by
      rw [inner_add_left, LinearMap.adjoint_inner_left]
      exact hp (x, A x) ((A.mem_graph_iff _).mpr rfl)
    exact eq_neg_of_add_eq_zero_left (inner_self_eq_zero.mp (h _))
  · intro hp q hq
    rw [LinearMap.mem_graph_iff] at hq
    rw [sumMetric, hp, hq, inner_neg_left, LinearMap.adjoint_inner_left, neg_add_cancel]

/-- The orthogonal representative parametrized by its second component. -/
def orthogonalLift : F →ₗ[ℂ] E × F :=
  (-LinearMap.adjoint A).prod LinearMap.id

theorem orthogonalLift_mem (y : F) (q : E × F) (hq : q ∈ A.graph) :
    sumMetric (orthogonalLift A y) q = 0 :=
  (mem_orthogonal_iff A _).mpr rfl q hq

/-- On the orthogonal complement the normal projection has matrix
`1 + A A*` in the parameter of `orthogonalLift`. -/
def gram : F →ₗ[ℂ] F := LinearMap.id + A.comp (LinearMap.adjoint A)

theorem normalProjection_lift (y : F) :
    normalProjection A (orthogonalLift A y) = gram A y := by
  change y - A (-(LinearMap.adjoint A y)) = y + A (LinearMap.adjoint A y)
  rw [map_neg, sub_neg_eq_add]

theorem gram_injective : Function.Injective (gram A) := by
  intro y z hyz
  have h : orthogonalLift A (y - z) ∈ A.graph := by
    rw [← ker_normalProjection, LinearMap.mem_ker, normalProjection_lift, map_sub, hyz,
      sub_self]
  have e := orthogonalLift_mem A (y - z) _ h
  have hzero : ∀ (p : E × F), sumMetric p p = 0 → p.2 = 0 := by
    intro p hp
    have hre := congrArg (@RCLike.re ℂ _) hp
    simp only [sumMetric, map_add, map_zero] at hre
    exact (re_inner_self_nonpos (𝕜 := ℂ)).mp
      ((le_add_of_nonneg_left inner_self_nonneg).trans_eq hre)
  exact sub_eq_zero.mp (hzero _ e)

def gramEquiv : F ≃ₗ[ℂ] F :=
  LinearEquiv.ofBijective (gram A)
    ⟨gram_injective A, LinearMap.injective_iff_surjective.mp (gram_injective A)⟩

/-- The unique orthogonal representative of a normal vector. -/
def normalRepresentative (y : F) : E × F :=
  orthogonalLift A ((gramEquiv A).symm y)

@[simp] theorem normalProjection_representative (y : F) :
    normalProjection A (normalRepresentative A y) = y := by
  rw [normalRepresentative, normalProjection_lift]
  exact (gramEquiv A).apply_symm_apply y

theorem normalRepresentative_unique (y : F) (p : E × F)
    (hn : normalProjection A p = y) (ho : ∀ q ∈ A.graph, sumMetric p q = 0) :
    p = normalRepresentative A y := by
  have hp : p = orthogonalLift A p.2 :=
    Prod.ext ((mem_orthogonal_iff A p).mp ho) rfl
  have h : gramEquiv A p.2 = y := by
    change gram A p.2 = y
    rw [← normalProjection_lift, ← hp, hn]
  exact hp.trans (congrArg (orthogonalLift A) ((gramEquiv A).eq_symm_apply.mpr h))

/-- The remark following `lem:graph_subfib`. Under `normalEquiv`, the
quotient metric pairs `(1 + A A*)⁻¹ y` with `z`. -/
theorem quotient_metric (y z : F) :
    sumMetric (normalRepresentative A y) (normalRepresentative A z) =
      ⟪(gramEquiv A).symm y, z⟫_ℂ := by
  have pair (v w : F) : sumMetric (orthogonalLift A v) (orthogonalLift A w) =
      ⟪v, gramEquiv A w⟫_ℂ := by
    change ⟪-(LinearMap.adjoint A v), -(LinearMap.adjoint A w)⟫_ℂ + ⟪v,w⟫_ℂ =
      ⟪v,w + A (LinearMap.adjoint A w)⟫_ℂ
    rw [inner_neg_left, inner_neg_right, neg_neg, LinearMap.adjoint_inner_left,
      inner_add_right, add_comm]
  rw [normalRepresentative, normalRepresentative, pair, LinearEquiv.apply_symm_apply]

end Metric

end NonlinearBKNMorphism.Graphs
