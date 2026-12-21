import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A local equivariant projection from a matrix algebra

Choose a linear left inverse P of the infinitesimal representation j.
The complementary component of z is z − j (P z). Multiplying the
exponential of P z with the translate of this component has derivative
the identity. Its local inverse therefore supplies the group coordinate.
-/

noncomputable section
namespace NonlinearBKNMorphism.Dolbeault.MatrixSlice

open Filter Set
open scoped ContDiff Topology

variable {V B : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup B] [NormedSpace ℂ B]

private theorem split (j : V →L[ℂ] B) (hj : Function.Injective j)
    [FiniteDimensional ℂ B] :
    ∃ P : B →L[ℂ] V, ∀ v, P (j v) = v := by
  have hker : LinearMap.ker j.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hj
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective (f := j.toLinearMap) hker
  refine ⟨p.toContinuousLinearMap,?_⟩
  intro v
  exact DFunLike.congr_fun hp v

private def complement (j : V →L[ℂ] B) (P : B →L[ℂ] V) : B →L[ℂ] B :=
  ContinuousLinearMap.id ℂ B - j.comp P

private theorem complement_apply (j : V →L[ℂ] B) (P : B →L[ℂ] V)
    (hp : ∀ v, P (j v) = v) (v : V) (z : B) :
    P (j v + complement j P z) = v ∧
    complement j P (j v + complement j P z) = complement j P z := by
  have he : P (j v + complement j P z) = v := by
    change P (j v + (z - j (P z))) = v
    rw [map_add,map_sub,hp,hp,sub_self,add_zero]
  refine ⟨he,?_⟩
  change j v + complement j P z - j (P (j v + complement j P z)) = _
  rw [he,add_sub_cancel_left]

variable (M : B →L[ℂ] B →L[ℂ] B) (e : B)
    (hl : ∀ u, M e u = u) (hr : ∀ u, M u e = u)
    (ha : ∀ u v w, M (M u v) w = M u (M v w))
    (j : V →L[ℂ] B) (f : V → B) (hf : ContDiffAt ℂ ω f 0) (he : f 0 = e)
    (hd : HasFDerivAt f j 0) (P : B →L[ℂ] V)

private def polar (z : B) : B := M (f (P z)) (e + complement j P z)

include hl he in
private theorem polar_zero : polar M e j f P 0 = e := by
  simp only [polar,map_zero,add_zero,he,hl]

include hl hr he hd in
private theorem polar_deriv :
    HasFDerivAt (polar M e j f P) (ContinuousLinearEquiv.refl ℂ B : B →L[ℂ] B) 0 := by
  have h₁ : HasFDerivAt (f ∘ P) (j.comp P) 0 := (show HasFDerivAt f j (P 0) from by rwa [map_zero]).comp 0 P.hasFDerivAt
  have h₂ : HasFDerivAt (fun z => e + complement j P z) (complement j P) 0 :=
    (complement j P).hasFDerivAt.const_add e
  have h := M.hasFDerivAt_of_bilinear h₁ h₂
  convert h using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro z
  change z = M (f (P 0)) (complement j P z) + M (j (P z)) (e + complement j P 0)
  rw [map_zero,map_zero,he,add_zero,hl,hr]
  exact (sub_add_cancel z (j (P z))).symm

include hl hr he hd hf in
private theorem polar_inverse [CompleteSpace B] :
    ∃ c : OpenPartialHomeomorph B B, ⇑c = polar M e j f P ∧ 0 ∈ c.source ∧
      c 0 = e ∧ ContDiffAt ℂ ω c.symm e := by
  let q := polar M e j f P
  have hs : ContDiffAt ℂ ω q 0 := by
    have hs₁ : ContDiffAt ℂ ω (f ∘ P) 0 :=
      (show ContDiffAt ℂ ω f (P 0) from by rwa [map_zero]).comp 0 P.contDiff.contDiffAt
    exact M.isBoundedBilinearMap.contDiff.contDiffAt.comp 0
      (hs₁.prodMk (contDiffAt_const.add (complement j P).contDiff.contDiffAt))
  have hq : HasFDerivAt q (ContinuousLinearEquiv.refl ℂ B : B →L[ℂ] B) 0 :=
    polar_deriv M e hl hr j f he hd P
  have h₀ : q 0 = e := polar_zero M e hl j f he P
  refine ⟨hs.toOpenPartialHomeomorph q hq (by simp),rfl,
    hs.mem_toOpenPartialHomeomorph_source hq (by simp),h₀,?_⟩
  exact h₀ ▸ hs.to_localInverse hq (by simp)

include hl hr ha hf he hd in
/-- A local group coordinate on the ambient algebra that intertwines local
left multiplication by the group with multiplication in the algebra. -/
theorem exists_read [FiniteDimensional ℂ B] [CompleteSpace B] (hj : Function.Injective j)
    (m : V × V → V) (hm : ContinuousAt m (0,0)) (hzero : m (0,0) = 0)
    (hprod : ∀ᶠ p in 𝓝 ((0 : V), (0 : V)), f (m p) = M (f p.1) (f p.2)) :
    ∃ r : B → V, r e = 0 ∧ ∀ᶠ b in 𝓝 e, ContDiffAt ℂ ω r b ∧
      ∀ᶠ v in 𝓝 0, f (r (M (f v) b)) = M (f v) (f (r b)) := by
  obtain ⟨P,hP⟩ := split j hj
  obtain ⟨c,hc,h₀,hce,hs⟩ := polar_inverse M e hl hr j f hf he hd P
  let r := P ∘ c.symm
  have hT : e ∈ c.target := hce ▸ c.map_source h₀
  have hz : c.symm e = 0 := hce ▸ c.left_inv h₀
  refine ⟨r,by simp [r,hz],?_⟩
  let a : V × B → V × V := fun p => (p.1,P p.2)
  let Z : V × B → B := fun p => j (m (a p)) + complement j P p.2
  have ha₀ : a (0,0) = (0,0) := by simp [a]
  have hca : ContinuousAt a (0,0) :=
    continuousAt_fst.prodMk (P.continuous.continuousAt.comp continuousAt_snd)
  have hcm : ContinuousAt m (a (0,0)) := ha₀.symm ▸ hm
  have hZ : ContinuousAt Z (0,0) :=
    (j.continuous.continuousAt.comp (hcm.comp hca)).add
      ((complement j P).continuous.continuousAt.comp continuousAt_snd)
  have hZ₀ : Z (0,0) = 0 := by simp [Z,ha₀,hzero]
  have H : ∀ᶠ p : V × B in 𝓝 (0,0),
      f (r (M (f p.1) (c p.2))) = M (f p.1) (f (P p.2)) := by
    rw [← ha₀] at hprod
    have hZs : Z (0,0) ∈ c.source := by rwa [hZ₀]
    filter_upwards [hZ.eventually (c.open_source.eventually_mem hZs),
      hca.eventually hprod] with p hp hmul
    change f (m (a p)) = M (f p.1) (f (P p.2)) at hmul
    obtain ⟨h₁,h₂⟩ := complement_apply j P hP (m (a p)) p.2
    change P (Z p) = _ at h₁
    change complement j P (Z p) = _ at h₂
    have hq : M (f p.1) (c p.2) = c (Z p) := by
      rw [hc]
      unfold polar
      rw [h₁,h₂,hmul,ha]
    unfold r
    rw [hq,Function.comp_apply,c.left_inv hp,h₁,hmul]
  let k : B × V → V × B := fun p => (p.2,c.symm p.1)
  have hk : ContinuousAt k (e,0) :=
    continuousAt_snd.prodMk (hs.continuousAt.comp continuousAt_fst)
  have hk₀ : k (e,0) = (0,0) := by simp [k,hz]
  rw [← hk₀] at H
  have H' := hk.eventually H
  rw [nhds_prod_eq] at H'
  filter_upwards [H'.curry, c.open_target.eventually_mem hT, hs.eventually (by simp)]
    with b hb hbt hbs
  refine ⟨P.contDiff.contDiffAt.comp b hbs,?_⟩
  filter_upwards [hb] with v hv
  change f (r (M (f v) (c (c.symm b)))) = M (f v) (f (r b)) at hv
  rwa [c.right_inv hbt] at hv

end NonlinearBKNMorphism.Dolbeault.MatrixSlice
