import NonlinearBKNMorphism.Geometry.Subfibrations.ComplexFrames
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A frame criterion for isomorphisms with pullback bundles

Use the actual Mathlib pullback and its total-space topology.
Holomorphicity of the inverse follows by inversion of the fiber
matrix, with no invertibility requirement on the base differential.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.ComplexFrames

open Bundle Filter
open scoped Manifold ContDiff Topology

variable {D X L Z V : Type*}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [TopologicalSpace X] [ChartedSpace D X]
  [NormedAddCommGroup L] [NormedSpace ℂ L] [TopologicalSpace Z] [ChartedSpace L Z]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {A : X → Type*} [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
  {B : Z → Type*} [∀ z, AddCommGroup (B z)] [∀ z, Module ℂ (B z)]
  (C : ComplexFrames D A V) (T : ComplexFrames L B V)
  (f : ContMDiffMap 𝓘(ℂ,D) 𝓘(ℂ,L) X Z ∞) (e : ∀ x, A x ≃ₗ[ℂ] B (f x))

local notation "I₀" => 𝓘(ℂ,D)
local notation "I₂" => (ModelWithCorners.prod 𝓘(ℂ,D) 𝓘(ℂ,V))
local notation "S₀" => TotalSpace V C.core.Fiber
local notation "S₁" => TotalSpace V (f *ᵖ T.core.Fiber)

/-- The canonical identification on the realized vector spaces. -/
def transport (x : X) : C.core.Fiber x ≃ₗ[ℂ] (f *ᵖ T.core.Fiber) x :=
  (C.identify x).symm.trans ((e x).trans (T.identify (f x)))

def totalEquiv : S₀ ≃ S₁ where
  toFun p := ⟨p.proj,transport C T f e p.proj p.2⟩
  invFun p := ⟨p.proj,(transport C T f e p.proj).symm p.2⟩
  left_inv p := by simp
  right_inv p := by simp

/-- The isomorphism covers the identity and implements the given linear
maps on all fibers, using the original frames on the target of `f`. -/
def HolomorphicPullback : Prop :=
  ContMDiffVectorBundle ∞ V C.core.Fiber I₀ ∧
  ContMDiffVectorBundle ∞ V (f *ᵖ T.core.Fiber) I₀ ∧
  ∃ Φ : Diffeomorph I₂ I₂ S₀ S₁ ∞,
    ∀ x (a : A x), Φ ⟨x,C.identify x a⟩ = ⟨x,T.identify (f x) (e x a)⟩

/-- A local matrix for the given map, using charts centered at the two
points. The matrix need only be correct on the overlap. -/
def Reads (x : X) (m : X → V →L[ℂ] V) : Prop :=
  ∀ y (hy : y ∈ C.source x) (hz : f y ∈ T.source (f x)) (a : A y),
    m y (C.frame x y hy a) = T.frame (f x) (f y) hz (e y a)

variable {C T f e}

private theorem Reads.triv {x : X} {m : X → V →L[ℂ] V}
    (h : Reads C T f e x m) (p : S₀)
    (hy : p.proj ∈ C.source x) (hz : f p.proj ∈ T.source (f x)) :
    m p.proj (trivializationAt V C.core.Fiber x p).2 =
      (trivializationAt V (f *ᵖ T.core.Fiber) x (totalEquiv C T f e p)).2 := by
  rcases p with ⟨y,b⟩
  obtain ⟨a,rfl⟩ := (C.identify y).surjective b
  change m y (C.core.localTriv x ⟨y,C.identify y a⟩).2 =
    (T.core.localTriv (f x) ⟨f y,T.identify (f y) (e y ((C.identify y).symm
      (C.identify y a)))⟩).2
  rw [LinearEquiv.symm_apply_apply, C.identify_local _ _ hy, T.identify_local _ _ hz]
  exact h y hy hz a

variable [FiniteDimensional ℂ V]

private theorem Reads.invertible {x : X} {m : X → V →L[ℂ] V}
    (h : Reads C T f e x m) : (m x).IsInvertible := by
  let l := (C.frame x x (C.mem x)).symm.trans
    ((e x).trans (T.frame (f x) (f x) (T.mem _)))
  refine ⟨l.toContinuousLinearEquiv, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨a,rfl⟩ := (C.frame x x (C.mem x)).surjective v
  change T.frame _ _ _ (e x ((C.frame x x (C.mem x)).symm
    (C.frame x x (C.mem x) a))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact (h x (C.mem x) (T.mem _) a).symm

variable (h : ∀ x, ∃ m : X → V →L[ℂ] V, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,V →L[ℂ] V) ∞ m x ∧
  Reads C T f e x m)

include h in
theorem map_iff {N H R : Type*} [NormedAddCommGroup R] [NormedSpace ℂ R]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℂ R H} (g : N → S₀) (z : N) :
    ContMDiffAt I I₂ ∞ g z ↔ ContMDiffAt I I₂ ∞ (totalEquiv C T f e ∘ g) z := by
  let _ := FiniteDimensional.completeSpace ℂ V
  obtain ⟨m,hm,hr⟩ := h (g z).proj
  rw [contMDiffAt_totalSpace_iff,contMDiffAt_totalSpace_iff]
  apply and_congr_right
  intro hg
  let q := fun u => (g u).proj
  have hm' : ContMDiffAt I 𝓘(ℂ,V →L[ℂ] V) ∞ (m ∘ q) z := hm.comp z hg
  have he : ∀ᶠ u in 𝓝 z, m (q u) (trivializationAt V C.core.Fiber (q z) (g u)).2 =
      (trivializationAt V (f *ᵖ T.core.Fiber) (q z) (totalEquiv C T f e (g u))).2 := by
    filter_upwards [hg.continuousAt.eventually ((C.isOpen _).eventually_mem (C.mem _)),
      (f.contMDiff.continuous.continuousAt.comp hg.continuousAt).eventually
        ((T.isOpen _).eventually_mem (T.mem _))] with u hu hv
    exact hr.triv _ hu hv
  constructor
  · intro ha
    exact (hm'.clm_apply ha).congr_of_eventuallyEq
      (Filter.EventuallyEq.symm he)
  · intro hb
    have hi : ContMDiffAt I 𝓘(ℂ,V →L[ℂ] V) ∞ (fun u => (m (q u)).inverse) z :=
      (hr.invertible.contDiffAt_map_inverse.comp_contMDiffAt hm).comp z hg
    apply (hi.clm_apply hb).congr_of_eventuallyEq
    filter_upwards [he,hm'.continuousAt.eventually hr.invertible.eventually_nhds]
      with u hu hv
    exact (hv.inverse_apply_eq.mpr hu.symm).symm

include h in
theorem holomorphic_of_reads : HolomorphicPullback C T f e := by
  let Φ := totalEquiv C T f e
  have hs : ContMDiff I₂ I₂ ∞ Φ :=
    fun z => (map_iff (I := I₂) h id z).mp contMDiffAt_id
  have ht : ContMDiff I₂ I₂ ∞ Φ.symm := by
    intro z
    apply (map_iff h Φ.symm z).mpr
    have he : totalEquiv C T f e ∘ Φ.symm = id := funext Φ.apply_symm_apply
    rw [he]
    exact contMDiffAt_id
  refine ⟨C.holomorphic_bundle, inferInstance, ⟨Φ,hs,ht⟩, ?_⟩
  intro x a
  change (⟨x,T.identify (f x) (e x ((C.identify x).symm (C.identify x a)))⟩ : S₁) = _
  rw [LinearEquiv.symm_apply_apply]

end NonlinearBKNMorphism.Subfibrations.ComplexFrames

