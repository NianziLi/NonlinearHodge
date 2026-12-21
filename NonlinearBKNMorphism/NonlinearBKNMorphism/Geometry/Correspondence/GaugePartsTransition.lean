import NonlinearBKNMorphism.Geometry.Correspondence.GaugeParts
import NonlinearBKNMorphism.Geometry.Correspondence.GaugeAdjoint

/-!
# Transitions between local lifts of the reduction

Left multiplication by a constant does not change the logarithmic
derivative. Right multiplication by a subgroup-valued function adds
a compact term after conjugation. The imaginary coefficient and the
bracket determining curvature therefore transform by the adjoint
action. We work on a manifold before passing to model coordinates.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Associated.GaugeParts

open Filter Global Graphs.Hamiltonian
open scoped Manifold Topology ContDiff

variable {G E S B H Z : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [ChartedSpace E G]
    [TopologicalSpace S] [NormedAddCommGroup B] [NormedSpace ℝ B] [ChartedSpace B S]
    [Group H] [TopologicalSpace H] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [ChartedSpace Z H] [LieGroup 𝓘(ℝ,Z) ∞ H]
    {g g₁ g₂ : S → G} {s : S} {k : S → H} {c : G}

local notation "JB" => 𝓘(ℝ,B)
local notation "JZ" => 𝓘(ℝ,Z)
local notation "JE" => 𝓘(ℝ,E)

/-- The left logarithmic derivative before a source chart is chosen. -/
def logDeriv (B E : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] [ChartedSpace B S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G] (g : S → G) (s : S) :
    B →L[ℝ] E :=
  (D E E (fun v : G => (g s)⁻¹ * v) (g s)).comp (D B E g s)

section Real

variable [NormedSpace ℝ E] [LieGroup 𝓘(ℝ,E) ∞ G]

private theorem mul_one_deriv {u v : S → G} (hu : MDifferentiableAt JB JE u s)
    (hv : MDifferentiableAt JB JE v s) (h₁ : u s = 1) (h₂ : v s = 1) (a : B) :
    D B E (fun t => u t * v t) s a = D B E u s a + D B E v s a := by
  have hm := (contMDiff_mul JE ∞ (G := G)).mdifferentiable (by simp) (u s,v s)
  have he := mfderiv_comp s hm (hu.prodMk hv)
  rw [mfderiv_prodMk hu hv] at he
  refine (DFunLike.congr_fun he a).trans ?_
  refine (mfderiv_prod_eq_add_apply hm).trans ?_
  change D E E (fun z => z * v s) (u s) (D B E u s a) +
    D E E (fun z => u s * z) (v s) (D B E v s a) = _
  rw [h₁,h₂,show (fun z : G => z * 1) = id from funext mul_one,
    show (fun z : G => 1 * z) = id from funext one_mul]
  unfold D
  rw [mfderiv_id]
  rfl

private def based (g : S → G) (s : S) : S → G := fun t => (g s)⁻¹ * g t

omit [LieGroup JE ∞ G] [TopologicalSpace S] [TopologicalSpace G] in
private theorem based_self (g : S → G) (s : S) : based g s s = 1 := inv_mul_cancel _

private theorem based_diff (hg : MDifferentiableAt JB JE g s) :
    MDifferentiableAt JB JE (based g s) s :=
  ((show ContMDiff JE JE ∞ (fun a : G => (g s)⁻¹ * a) from
    contMDiff_const.mul contMDiff_id).mdifferentiable (by simp) _).comp s hg

private theorem based_deriv (hg : MDifferentiableAt JB JE g s) (a : B) :
    D B E (based g s) s a = logDeriv B E g s a :=
  DFunLike.congr_fun (mfderiv_comp s
    ((show ContMDiff JE JE ∞ (fun x : G => (g s)⁻¹ * x) from
      contMDiff_const.mul contMDiff_id).mdifferentiable (by simp) _) hg) a

theorem logDeriv_transition (j : H →* G) (hj : ContMDiff JZ JE ∞ j)
    (h₁ : MDifferentiableAt JB JE g₁ s) (h₂ : MDifferentiableAt JB JE g₂ s)
    (hk : MDifferentiableAt JB JZ k s)
    (he : ∀ᶠ t in 𝓝 s, g₂ t = c * g₁ t * j (k t)) (a : B) :
    logDeriv B E g₂ s a = adjoint E (j (k s)⁻¹) (logDeriv B E g₁ s a) +
      D Z E j 1 (logDeriv B Z k s a) := by
  let A := conjugate (j (k s)⁻¹)
  let u := A ∘ based g₁ s
  let v := j ∘ based k s
  have hu : MDifferentiableAt JB JE u s :=
    ((conjugate_smooth (E := E) _).mdifferentiable (by simp) _).comp s (based_diff h₁)
  have hv : MDifferentiableAt JB JE v s :=
    (hj.mdifferentiable (by simp) _).comp s (based_diff hk)
  have hu₁ : u s = 1 := by rw [show u s = A (based g₁ s s) from rfl,based_self,map_one]
  have hv₁ : v s = 1 := by rw [show v s = j (based k s s) from rfl,based_self,map_one]
  have eq : based g₂ s =ᶠ[𝓝 s] fun t => u t * v t := by
    filter_upwards [he] with t ht
    change (g₂ s)⁻¹ * g₂ t =
      j (k s)⁻¹ * ((g₁ s)⁻¹ * g₁ t) * (j (k s)⁻¹)⁻¹ * j ((k s)⁻¹ * k t)
    rw [he.self_of_nhds,ht,map_mul,map_inv]
    group
  have du : D B E u s a = adjoint E (j (k s)⁻¹) (logDeriv B E g₁ s a) := by
    have d := mfderiv_comp s (f := based g₁ s) (g := A)
      ((conjugate_smooth (E := E) _).mdifferentiable (by simp) _) (based_diff h₁)
    rw [← based_deriv h₁]
    rw [based_self] at d
    exact DFunLike.congr_fun d a
  have dv : D B E v s a = D Z E j 1 (logDeriv B Z k s a) := by
    have d := mfderiv_comp s (f := based k s) (g := j)
      (hj.mdifferentiable (by simp) _) (based_diff hk)
    rw [← based_deriv hk]
    rw [based_self] at d
    exact DFunLike.congr_fun d a
  rw [← based_deriv h₂]
  refine (DFunLike.congr_fun (eq.mfderiv_eq (I := JB) (I' := JE)) a).trans ?_
  rw [← du,← dv]
  exact mul_one_deriv hu hv hu₁ hv₁ a

end Real

variable [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Z →L[ℝ] E}

def MAt (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] [ChartedSpace B S]
    (hi : Function.Injective ι) (σ : CompactConjugation (LinearMap.range ι.toLinearMap))
    (g : S → G) (s : S) : B →L[ℝ] Z :=
  (re hi σ).comp (logDeriv B E g s)

def ψAt (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] [ChartedSpace B S]
    (hi : Function.Injective ι) (σ : CompactConjugation (LinearMap.range ι.toLinearMap))
    (g : S → G) (s : S) : B →L[ℝ] Z :=
  (im hi σ).comp (logDeriv B E g s)

section Param

variable (hi : Function.Injective ι) (σ : CompactConjugation (LinearMap.range ι.toLinearMap))
    {T W : Type*} [TopologicalSpace T] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [ChartedSpace W T] {w : T → S} {t : T}

omit [FiniteDimensional ℂ E] in
theorem logDeriv_comp (hg : MDifferentiableAt JB JE g (w t))
    (hw : MDifferentiableAt 𝓘(ℝ,W) JB w t) (a : W) :
    logDeriv W E (g ∘ w) t a = logDeriv B E g (w t) (D W B w t a) := by
  unfold logDeriv D
  rw [mfderiv_comp t hg hw]
  rfl

theorem ψAt_comp (hg : MDifferentiableAt JB JE g (w t))
    (hw : MDifferentiableAt 𝓘(ℝ,W) JB w t) (a : W) :
    ψAt W hi σ (g ∘ w) t a = ψAt B hi σ g (w t) (D W B w t a) :=
  congrArg (im hi σ) (logDeriv_comp hg hw a)

theorem MAt_comp (hg : MDifferentiableAt JB JE g (w t))
    (hw : MDifferentiableAt 𝓘(ℝ,W) JB w t) (a : W) :
    MAt W hi σ (g ∘ w) t a = MAt B hi σ g (w t) (D W B w t a) :=
  congrArg (re hi σ) (logDeriv_comp hg hw a)

theorem ψ_comp {g : B → G} {w : W → B} {t : W}
    (hg : MDifferentiableAt JB JE g (w t)) (hw : DifferentiableAt ℝ w t) (a : W) :
    ψ hi σ (g ∘ w) t a = ψ hi σ g (w t) (fderiv ℝ w t a) := by
  have h := ψAt_comp hi σ hg hw.mdifferentiableAt a
  unfold D at h
  rw [mfderiv_eq_fderiv] at h
  exact h

theorem M_comp {g : B → G} {w : W → B} {t : W}
    (hg : MDifferentiableAt JB JE g (w t)) (hw : DifferentiableAt ℝ w t) (a : W) :
    M hi σ (g ∘ w) t a = M hi σ g (w t) (fderiv ℝ w t a) := by
  have h := MAt_comp hi σ hg hw.mdifferentiableAt a
  unfold D at h
  rw [mfderiv_eq_fderiv] at h
  exact h

end Param

section Transition

variable [LieGroup 𝓘(ℝ,E) ∞ G] [LieGroup 𝓘(ℂ,E) ∞ G]
    (j : H →* G) (hj : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ j)
    (hi : Function.Injective (D Z E j 1))
    (σ : CompactConjugation (LinearMap.range (D Z E j 1).toLinearMap))
    (h₁ : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,E) g₁ s)
    (h₂ : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,E) g₂ s)
    (hk : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,Z) k s)
    (he : ∀ᶠ t in 𝓝 s, g₂ t = c * g₁ t * j (k t))

local notation "J" => D Z E j 1

include hj h₁ h₂ hk he

private theorem split_transition (a : B) :
    logDeriv B E g₂ s a =
      J (adjoint Z (k s)⁻¹ (MAt B hi σ g₁ s a) + logDeriv B Z k s a) +
      Complex.I • J (adjoint Z (k s)⁻¹ (ψAt B hi σ g₁ s a)) := by
  have hs : logDeriv B E g₁ s a =
      J (MAt B hi σ g₁ s a) + Complex.I • J (ψAt B hi σ g₁ s a) :=
    (re_im hi σ _).symm
  rw [logDeriv_transition j hj h₁ h₂ hk he,hs,map_add,adjoint_complex_smul,
    map_add,map_adjoint j hj,map_adjoint j hj,map_inv]
  abel

theorem ψAt_transition (a : B) :
    ψAt B hi σ g₂ s a = adjoint Z (k s)⁻¹ (ψAt B hi σ g₁ s a) := by
  change im hi σ (logDeriv B E g₂ s a) = _
  rw [split_transition j hj hi σ h₁ h₂ hk he,im_apply]

theorem MAt_transition (a : B) :
    MAt B hi σ g₂ s a =
      adjoint Z (k s)⁻¹ (MAt B hi σ g₁ s a) + logDeriv B Z k s a := by
  change re hi σ (logDeriv B E g₂ s a) = _
  rw [split_transition j hj hi σ h₁ h₂ hk he,re_apply]

theorem commutator_transition (a b : B) :
    commutator H (ψAt B hi σ g₂ s a) (ψAt B hi σ g₂ s b) =
      adjoint Z (k s)⁻¹ (commutator H (ψAt B hi σ g₁ s a) (ψAt B hi σ g₁ s b)) := by
  rw [ψAt_transition j hj hi σ h₁ h₂ hk he,ψAt_transition j hj hi σ h₁ h₂ hk he,
    adjoint_commutator]

end Transition

section Model

variable [LieGroup 𝓘(ℝ,E) ∞ G] [LieGroup 𝓘(ℂ,E) ∞ G]
    (j : H →* G) (hj : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ j)
    (hi : Function.Injective (D Z E j 1))
    (σ : CompactConjugation (LinearMap.range (D Z E j 1).toLinearMap))
    {g₁ g₂ : B → G} {k : B → H} {s : B}

include hj

theorem ψ_transition (h₁ : MDifferentiableAt JB JE g₁ s)
    (h₂ : MDifferentiableAt JB JE g₂ s) (hk : MDifferentiableAt JB JZ k s)
    (he : ∀ᶠ t in 𝓝 s, g₂ t = c * g₁ t * j (k t)) (a : B) :
    ψ hi σ g₂ s a = adjoint Z (k s)⁻¹ (ψ hi σ g₁ s a) :=
  ψAt_transition j hj hi σ h₁ h₂ hk he a

theorem M_transition (h₁ : MDifferentiableAt JB JE g₁ s)
    (h₂ : MDifferentiableAt JB JE g₂ s) (hk : MDifferentiableAt JB JZ k s)
    (he : ∀ᶠ t in 𝓝 s, g₂ t = c * g₁ t * j (k t)) (a : B) :
    M hi σ g₂ s a = adjoint Z (k s)⁻¹ (M hi σ g₁ s a) + gaugeForm Z k s a :=
  MAt_transition j hj hi σ h₁ h₂ hk he a

theorem curvature_transition (h₁ : ContMDiffAt JB JE ∞ g₁ s)
    (h₂ : ContMDiffAt JB JE ∞ g₂ s) (hk : MDifferentiableAt JB JZ k s)
    (he : ∀ᶠ t in 𝓝 s, g₂ t = c * g₁ t * j (k t)) (a b : B) :
    FiberFrame.curvature (commutator H) (M hi σ g₂) s a b =
      adjoint Z (k s)⁻¹ (FiberFrame.curvature (commutator H) (M hi σ g₁) s a b) := by
  rw [curvature j hj hi σ h₂,curvature j hj hi σ h₁]
  exact commutator_transition j hj hi σ (h₁.mdifferentiableAt (by simp))
    (h₂.mdifferentiableAt (by simp)) hk he a b

end Model

end NonlinearBKNMorphism.Coupling.Associated.GaugeParts
