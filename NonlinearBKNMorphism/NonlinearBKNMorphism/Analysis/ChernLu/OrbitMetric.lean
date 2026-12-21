import NonlinearBKNMorphism.Analysis.ChernLu.CartanCurvature

/-!
# The metric on a semisimple homogeneous quotient

Start with an invariant symmetric form on the group, negative on
the stabilizer and inducing the Riemannian metric on the quotient.
The projection is surjective by local lifting. The metric identifies
the tangent space with the orthogonal complement of the stabilizer.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Filter Bochner Coupling.Global Coupling.Associated Semisimple NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology InnerProductSpace

attribute [local instance high] InnerProductSpace.complexToReal

namespace HomogeneousOrbit

universe u

variable {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G]
    {Y : ComplexManifold.{u}} {η : Subfibrations.TwoForm Y.model Y.carrier}
    (P : HomogeneousOrbit G E η)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)

local instance : IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Graphs.realBaseSmooth _ _

theorem projection_surjective : Function.Surjective (P.projection hη) := by
  let o := P.π 1
  obtain ⟨σ,hs,he⟩ := P.localLift o
  let f := fun y => σ y * (σ o)⁻¹
  have hf : ContMDiffAt 𝓘(ℝ,Y.model) 𝓘(ℝ,E) ∞ f o := hs.mul contMDiffAt_const
  have h₀ : f o = 1 := mul_inv_cancel _
  have ha : P.π (σ o) = P.π 1 := he.self_of_nhds
  have hi : P.π (σ o)⁻¹ = P.π 1 := by
    calc P.π (σ o)⁻¹ = P.translate (σ o)⁻¹ (P.π 1) := by rw [P.translate_project,mul_one]
         _ = P.translate (σ o)⁻¹ (P.π (σ o)) := by rw [ha]
         _ = P.π 1 := by rw [P.translate_project,inv_mul_cancel]
  have hh : P.π ∘ f =ᶠ[𝓝 o] id := by
    filter_upwards [he] with y hy
    change P.π (σ y * (σ o)⁻¹) = y
    rw [← P.translate_project,hi,P.translate_project,mul_one]
    exact hy
  have hm := mfderiv_comp o (f := f) (g := P.π)
    (P.smooth.mdifferentiable (by simp) _) (hf.mdifferentiableAt (by simp))
  rw [hh.mfderiv_eq,mfderiv_id,h₀] at hm
  intro x
  obtain ⟨v,rfl⟩ := (unitary η hη o).surjective x
  exact ⟨D Y.model E f o v,congrArg (unitary η hη o) (DFunLike.congr_fun hm.symm v)⟩

end HomogeneousOrbit

variable {G E V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

structure OrbitMetric (G : Type*) [Group G] [TopologicalSpace G]
    [ChartedSpace E G] (p : E →L[ℝ] V) where
  B : E →L[ℝ] E →L[ℝ] ℝ
  symmetric : ∀ a b, B a b = B b a
  invariant : ∀ g : G, ∀ a b, B (adjoint E g a) (adjoint E g b) = B a b
  negative : ∀ a, p a = 0 → a ≠ 0 → B a a < 0
  induced : ∀ a, (∀ b, p b = 0 → B a b = 0) → ∀ b, B a b = ⟪p a,p b⟫_ℝ

namespace OrbitMetric

variable {p : E →L[ℝ] V} (M : OrbitMetric G p)

omit [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E] in
theorem injective : Function.Injective M.B := by
  intro a b hab
  let z := a - b
  have he (x : E) : M.B z x = 0 := by rw [show z = a-b from rfl,map_sub M.B,hab,sub_self,zero_apply]
  have hz : p z = 0 := by
    have h := M.induced z (fun x _ => he x) z
    rw [he] at h
    exact inner_self_eq_zero.mp h.symm
  by_contra h
  exact (M.negative _ hz (sub_ne_zero.mpr h)).ne (he _)

def dual : E ≃L[ℝ] (E →L[ℝ] ℝ) :=
  let hd : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _).finrank_eq]
    simp
  (LinearEquiv.ofBijective M.B.toLinearMap ⟨M.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp M.injective⟩).toContinuousLinearEquiv

def lift : V →L[ℝ] E :=
  M.dual.symm.toContinuousLinearMap.comp
    (((ContinuousLinearMap.compL ℝ E V ℝ).flip p).comp (innerSL ℝ))

omit [LieGroup 𝓘(ℝ,E) ∞ G] in
theorem metric (x : V) (b : E) : M.B (M.lift x) b = ⟪x,p b⟫_ℝ :=
  DFunLike.congr_fun (M.dual.apply_symm_apply ((innerSL ℝ x).comp p)) b

omit [LieGroup 𝓘(ℝ,E) ∞ G] in
theorem right (hs : Function.Surjective p) (x : V) : p (M.lift x) = x := by
  apply ext_inner_right ℝ
  intro y
  obtain ⟨b,rfl⟩ := hs y
  rw [← M.induced (M.lift x) (by intro a ha; rw [M.metric,ha,inner_zero_right]),M.metric]

local notation "L" => Semisimple.bracket G E
local notation "J" => Complex.I

/-- Differentiate invariance of B at the identity in chart coordinates. -/
theorem infinitesimal (a b d : E) : M.B (L a b) d = M.B a (L b d) := by
  let c := chartAt E (1:G)
  let q := c 1
  let f := fun (u z : E) => adjoint E (c.symm z) u
  have hu : (1:G) ∈ c.source := mem_chart_source _ _
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm q :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (x := (1:G))).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hu))
  have h₀ (u : E) : f u q = u := by
    unfold f q
    rw [c.left_inv hu,adjoint_one_apply]
  have hf (u : E) : DifferentiableAt ℝ (f u) q := by
    have h := ((smooth_adjoint_apply (K := G) u) (c.symm q)).comp q hc
    exact (contMDiffAt_iff_contDiffAt.mp h).differentiableAt (by simp)
  have hd (u : E) : fderiv ℝ (f u) q b = L b u := by
    rw [bracket_apply]
    exact coord_deriv ((smooth_adjoint_apply (K := G) u).mdifferentiable (by simp) 1) b
  have he : (fun z => M.B (f a z) (f d z)) = fun _ => M.B a d :=
    funext fun z => M.invariant (c.symm z) a d
  have hp := (M.B.hasFDerivAt.comp q (hf a).hasFDerivAt).clm_apply (hf d).hasFDerivAt
  have h : fderiv ℝ (fun z => M.B (f a z) (f d z)) q b =
      M.B (f a q) (fderiv ℝ (f d) q b) + M.B (fderiv ℝ (f a) q b) (f d q) :=
    DFunLike.congr_fun hp.fderiv b
  rw [he,fderiv_const_apply,zero_apply,h₀,h₀,hd,hd,CartanPair.anti_bracket b a,map_neg M.B,neg_apply] at h
  linarith

theorem generator (χ : E →L[ℝ] ℝ)
    (hχ : ∀ a b : E, χ (commutator G a b) = ⟪J • p a,p b⟫_ℝ) (a : E) :
    L (M.dual.symm χ) a = M.lift (J • p a) := by
  apply M.injective
  ext b
  have he : M.B (M.dual.symm χ) = χ := M.dual.apply_symm_apply χ
  rw [M.infinitesimal,he,bracket_apply,hχ,M.metric]

/-- The relation Jβ(x,y) = β(Jx,y) + β(x,Jy) forces a real bilinear
map β to vanish, since its inputs have weights ±1. -/
private theorem weight_zero {β : V → V → V}
    (hl : ∀ v w, β (-v) w = -β v w)
    (hr : ∀ v w, β v (-w) = -β v w)
    (hi : ∀ x y, J • β x y = β (J • x) y + β x (J • y)) (x y : V) : β x y = 0 := by
  have h₂ (v w : V) : β v w = β (J • v) (J • w) + β (J • v) (J • w) := by
    have h := congrArg (fun a : V => J • a) (hi v w)
    rw [smul_add,hi (J • v) w,hi v (J • w),smul_smul,smul_smul,smul_smul,Complex.I_mul_I,
      neg_one_smul,neg_one_smul,neg_one_smul,hl,hr] at h
    calc β v w = -β v w + (β v w + β v w) := by abel
         _ = _ := by rw [h]; abel
  have he := h₂ (J • x) (J • y)
  rw [smul_smul,smul_smul,Complex.I_mul_I,neg_one_smul,neg_one_smul,hl,hr,neg_neg] at he
  have h : (3 : ℝ) • β x y = 0 := by
    rw [show (3:ℝ) = 1+1+1 from by norm_num,add_smul,add_smul,one_smul]
    have hh := h₂ x y
    rw [he] at hh
    calc β x y + β x y + β x y = (β x y + β x y + (β x y + β x y)) - β x y := by abel
         _ = 0 := by rw [← hh,sub_self]
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

theorem odd (hs : Function.Surjective p) (χ : E →L[ℝ] ℝ)
    (hχ : ∀ a b : E, χ (commutator G a b) = ⟪J • p a,p b⟫_ℝ) (x y : V) :
    p (L (M.lift x) (M.lift y)) = 0 := by
  apply weight_zero (β := fun v w => p (L (M.lift v) (M.lift w))) _ _ _ x y
  · intro a b
    rw [map_neg M.lift,map_neg L,neg_apply,map_neg p]
  · intro a b
    rw [map_neg M.lift,map_neg,map_neg p]
  · intro a b
    have he := congrArg p (bracket_jacobi G E (M.dual.symm χ) (M.lift a) (M.lift b))
    rw [M.generator χ hχ,M.generator χ hχ,M.generator χ hχ,
      M.right hs,M.right hs,M.right hs,map_add] at he
    exact he

def pair (hs : Function.Surjective p) (χ : E →L[ℝ] ℝ)
    (hχ : ∀ a b : E, χ (commutator G a b) = ⟪J • p a,p b⟫_ℝ) : CartanPair G p where
  i := M.lift
  right := M.right hs
  B := M.B
  symmetric := M.symmetric
  invariant := M.invariant
  metric := M.metric
  negative := M.negative
  odd := M.odd hs χ hχ

end OrbitMetric
end NonlinearBKNMorphism.ChernLu.Normal
