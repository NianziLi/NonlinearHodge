import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Holomorphic continuation of a vector in a kernel of constant dimension

The defining family may be infinite and the dimension hypothesis may be
restricted to an arbitrary subset.  At the center, each coordinate of a
complementary projection belongs to the span of the defining functionals.
Continue those finite linear combinations to nearby parameters, then add
the projection to the original kernel.  The result is the identity at the
center and sends the nearby kernels into the original one.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy

open Filter
open scoped Topology

variable {E W A : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

private def commonKernel (L : E → A → W →L[ℂ] ℂ) (z : E) : Submodule ℂ W :=
  ⨅ i, LinearMap.ker (L z i).toLinearMap

omit [FiniteDimensional ℂ W] [NormedAddCommGroup E] [NormedSpace ℂ E] in
private theorem mem_commonKernel (L : E → A → W →L[ℂ] ℂ) (z : E) (w : W) :
    w ∈ commonKernel L z ↔ ∀ i, L z i w = 0 :=
  Submodule.mem_iInf _

private theorem extend_covector (x : E) (L : E → A → W →L[ℂ] ℂ)
    (hd : ∀ i, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ (fun u => L u i) z)
    (p : W →ₗ[ℂ] ℂ) (hp : commonKernel L x ≤ LinearMap.ker p) :
    ∃ q : E → W →L[ℂ] ℂ, (q x).toLinearMap = p ∧
      (∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z) ∧
      ∀ z w, w ∈ commonKernel L z → q z w = 0 := by
  have hm := FiniteDimensional.mem_span_of_iInf_ker_le_ker
    (L := fun i => (L x i).toLinearMap) hp
  clear hp
  induction hm using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i,rfl⟩ := hf
    exact ⟨fun z => L z i,rfl,hd i,fun z w h => (mem_commonKernel L z w).mp h i⟩
  | zero =>
    exact ⟨fun _ => 0,rfl,Eventually.of_forall fun _ => differentiableAt_const _,
      fun _ _ _ => rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨u,rfl,du,hu⟩ := hf
    obtain ⟨v,rfl,dv,hv⟩ := hg
    refine ⟨fun t => u t + v t,rfl,?_,?_⟩
    · exact (du.and dv).mono fun _ h => h.1.add h.2
    · intro z w h
      change u z w + v z w = 0
      rw [hu z w h,hv z w h,add_zero]
  | smul a f _ hf =>
    obtain ⟨u,rfl,du,hu⟩ := hf
    refine ⟨fun t => a • u t,rfl,du.mono fun _ h => h.const_smul a,?_⟩
    intro z w h
    change a • u z w = 0
    rw [hu z w h,smul_zero]

private def rows {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ W) :
    (ι → W →L[ℂ] ℂ) →L[ℂ] (W →L[ℂ] W) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => b.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi f)
      map_add' := by
        intro f g
        apply ContinuousLinearMap.ext
        intro v
        change b.equivFun.symm ((fun i => f i v) + (fun i => g i v)) = _
        exact map_add _ _ _
      map_smul' := by
        intro a f
        apply ContinuousLinearMap.ext
        intro v
        change b.equivFun.symm (a • (fun i => f i v)) = _
        exact map_smul _ _ _ }

private theorem kernel_operator (x : E) (L : E → A → W →L[ℂ] ℂ)
    (hd : ∀ i, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ (fun u => L u i) z) :
    ∃ F : E → W →L[ℂ] W, F x = 1 ∧ (∀ᶠ z in 𝓝 x, DifferentiableAt ℂ F z) ∧
      ∀ z, (commonKernel L z).map (F z).toLinearMap ≤ commonKernel L x := by
  let K := commonKernel L x
  obtain ⟨p,hp⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  let P := (K.subtype.comp p).toContinuousLinearMap
  have hP (v : W) (hv : v ∈ K) : P v = v :=
    congrArg Subtype.val (DFunLike.congr_fun hp (⟨v,hv⟩ : K))
  let b := Module.finBasis ℂ W
  let r (i : Fin (Module.finrank ℂ W)) :=
    (b.coord i).comp (LinearMap.id - P.toLinearMap)
  have hr (i) : K ≤ LinearMap.ker (r i) := by
    intro v hv
    change b.coord i (v - P v) = 0
    rw [hP v hv,sub_self,map_zero]
  choose q hq dq hvan using fun i => extend_covector x L hd (r i) (hr i)
  let F (z : E) := P + rows b (fun i => q i z)
  refine ⟨F,?_,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    have he : (fun i => q i x v) = b.equivFun (v - P v) :=
      funext fun i => DFunLike.congr_fun (hq i) v
    change P v + b.equivFun.symm (fun i => q i x v) = v
    rw [he,b.equivFun.symm_apply_apply,add_sub_cancel]
  · filter_upwards [eventually_all.mpr dq] with z hz
    exact (differentiableAt_const P).add ((rows b).differentiableAt.comp z
      (show DifferentiableAt ℂ (fun t i => q i t) z from differentiableAt_pi.mpr hz))
  · intro z w hw
    obtain ⟨v,hv,rfl⟩ := hw
    have he : (fun i => q i z v) = 0 := funext fun i => hvan i z v hv
    change P v + b.equivFun.symm (fun i => q i z v) ∈ K
    rw [he,map_zero,add_zero]
    exact (p v).property

/-- Continue a common kernel vector holomorphically near the base point.
The equations are imposed only at nearby points of the given subset. -/
theorem kernel_continuation (x : E) (s : Set E) (_hx : x ∈ s)
    (L : E → A → W →L[ℂ] ℂ)
    (hd : ∀ i, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ (fun u => L u i) z)
    (hr : ∀ z ∈ s, Module.finrank ℂ (⨅ i, LinearMap.ker (L z i).toLinearMap : Submodule ℂ W) =
      Module.finrank ℂ (⨅ i, LinearMap.ker (L x i).toLinearMap : Submodule ℂ W))
    (w : W) (hw : ∀ i, L x i w = 0) :
    ∃ f : E → W, f x = w ∧ (∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z) ∧
      ∀ᶠ z in 𝓝 x, z ∈ s → ∀ i, L z i (f z) = 0 := by
  let _ := FiniteDimensional.completeSpace ℂ W
  obtain ⟨F,hxF,dF,hF⟩ := kernel_operator x L hd
  have hi : ∀ᶠ z in 𝓝 x, IsUnit (F z) :=
    dF.self_of_nhds.continuousAt.eventually
      (Units.isOpen.eventually_mem (show IsUnit (F x) by rw [hxF]; exact isUnit_one))
  let f (z : E) := Ring.inverse (F z) w
  have hsolve (z : E) (hz : IsUnit (F z)) : F z (f z) = w :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel (F z) hz) w
  refine ⟨f,?_,?_,?_⟩
  · have h := hsolve x hi.self_of_nhds
    rw [hxF] at h
    exact h
  · filter_upwards [hi,dF] with z hz dz
    exact ((differentiableAt_inverse (𝕜 := ℂ) hz).comp z dz).clm_apply
      (differentiableAt_const w)
  · filter_upwards [hi] with z hz
    intro hs
    have hb := ContinuousLinearMap.isUnit_iff_bijective.mp hz
    let e := LinearEquiv.ofBijective (F z).toLinearMap hb
    have he : (commonKernel L z).map (F z).toLinearMap = commonKernel L x :=
      Submodule.eq_of_le_of_finrank_eq (hF z) ((e.finrank_map_eq _).trans (hr z hs))
    have hmem : w ∈ (commonKernel L z).map (F z).toLinearMap :=
      he.symm ▸ (mem_commonKernel L x w).mpr hw
    obtain ⟨v,hv,hv'⟩ := hmem
    rw [hb.1 ((hsolve z hz).trans hv'.symm)]
    exact (mem_commonKernel L z v).mp hv

end NonlinearBKNMorphism.ProjectiveMonodromy
