import NonlinearBKNMorphism.Geometry.Coupling.AssociatedComoment
import NonlinearBKNMorphism.Geometry.Coupling.Minimal
import Mathlib.Tactic.LinearCombination
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The associated-bundle connection and its minimal coupling

In a reduction frame over a base chart let A be the connection form,
τ the infinitesimal action and m the normalized moment map. The connection
lifts b to (b, τ(A b)). We compute the Lie brackets of these lifts, the
derivative of the comoment, and the evaluation of the form
pr₂*W − d⟨m,A⟩ on horizontal and vertical vectors.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Associated
open VectorField Filter Set
open scoped Manifold Topology ContDiff

/-- A symplectic chart on the reference fiber. Only the differential
of the Hamiltonian and the infinitesimal moment identity are used
to identify the Lie bracket of the actual vector fields. -/
structure FiberFrame (L E : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (C : L → L → L) where
  U : Set E
  uopen : IsOpen U
  W : E → TwoForm E
  regular : ∀ y ∈ U, DifferentiableAt ℝ W y
  closed : ∀ y ∈ U, extDeriv W y = 0
  nonsingular : ∀ y ∈ U, ∀ a b, (∀ v, W y ![a,v] = W y ![b,v]) → a = b
  τ : E → L →L[ℝ] E
  smooth : ∀ y ∈ U, DifferentiableAt ℝ τ y
  m : E → L →L[ℝ] ℝ
  mreg : ∀ y ∈ U, ContDiffAt ℝ ∞ m y
  hamiltonian : ∀ y ∈ U, ∀ a v, fderiv ℝ (fun z => m z a) y v = -W y ![τ y a,v]
  bracket : ∀ y ∈ U, ∀ a b, m y (C a b) = W y ![τ y a,τ y b]

namespace FiberFrame
variable {L E B : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : L → L → L}
    (F : FiberFrame L E C) {y : E}

def field (a : L) (z : E) := F.τ z a

theorem diff_field (hy : y ∈ F.U) (a : L) : DifferentiableAt ℝ (F.field a) y :=
  (F.smooth y hy).clm_apply (differentiableAt_const _)

private theorem derivative_pair (hy : y ∈ F.U) (a : L) {V : E → E}
    (hV : DifferentiableAt ℝ V y) (b : L) :
    fderiv ℝ (pairing F.W (F.field a) V) y (F.field b y) =
      F.W y ![F.field a y,lieBracket ℝ (F.field b) V y] -
      fderiv ℝ (pairing F.W (F.field b) (F.field a)) y (V y) := by
  let h (z : E) := F.m z a
  have hr : ContDiffAt ℝ ∞ h y := (F.mreg y hy).clm_apply contDiffAt_const
  have he := fderiv_apply_lieBracket hr (by simp) (F.diff_field hy b) hV
  have h₁ : (fun z => fderiv ℝ h z (V z)) =ᶠ[𝓝 y] -pairing F.W (F.field a) V :=
    (F.uopen.eventually_mem hy).mono fun z hz => F.hamiltonian z hz a (V z)
  have h₂ : (fun z => fderiv ℝ h z (F.field b z)) =ᶠ[𝓝 y]
      pairing F.W (F.field b) (F.field a) := by
    filter_upwards [F.uopen.eventually_mem hy] with z hz
    exact (F.hamiltonian z hz a _).trans (swap_two _ _ _).symm
  rw [h₁.fderiv_eq, h₂.fderiv_eq, fderiv_neg] at he
  unfold h at he
  rw [F.hamiltonian y hy] at he
  simp only [neg_apply] at he
  unfold field at *
  linear_combination he

/-- The infinitesimal action intertwines brackets. This conclusion
comes from the closedness and nondegeneracy of the fiber form. -/
theorem lie (hy : y ∈ F.U) (a b : L) :
    lieBracket ℝ (F.field a) (F.field b) y = F.field (C a b) y := by
  apply F.nonsingular y hy
  intro v
  let V : E → E := fun _ => v
  have hV : DifferentiableAt ℝ V y := differentiableAt_const _
  have h := cartan_two (F.regular y hy) (F.diff_field hy a) (F.diff_field hy b) hV
  have he : pairing F.W (F.field a) (F.field b) =ᶠ[𝓝 y] fun z => F.m z (C a b) :=
    (F.uopen.eventually_mem hy).mono fun z hz => (F.bracket z hz a b).symm
  have hrev : pairing F.W (F.field b) (F.field a) =
      -(pairing F.W (F.field a) (F.field b)) := funext fun z => swap_two _ _ _
  rw [F.closed y hy, F.derivative_pair hy b hV a, F.derivative_pair hy a hV b,
    hrev, fderiv_neg, he.fderiv_eq, F.hamiltonian y hy,
    swap_two _ (lieBracket ℝ (F.field a) V y),
    swap_two _ (lieBracket ℝ (F.field b) V y)] at h
  change (0 : ℝ) = _ at h
  simp only [neg_apply] at h
  rw [F.hamiltonian y hy] at h
  unfold V field at *
  linear_combination h

variable [NormedAddCommGroup B] [NormedSpace ℝ B] {x : B × E}

private theorem moving {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {g : E → L →L[ℝ] D} {ξ : B → L} (hg : DifferentiableAt ℝ g x.2)
    (hξ : DifferentiableAt ℝ ξ x.1) (v : B × E) :
    fderiv ℝ (fun z : B × E => g z.2 (ξ z.1)) x v =
      g x.2 (fderiv ℝ ξ x.1 v.1) + fderiv ℝ (fun t => g t (ξ x.1)) x.2 v.2 := by
  have a := (hg.hasFDerivAt.comp x (hasFDerivAt_snd (𝕜 := ℝ)))
  have b := (hξ.hasFDerivAt.comp x (hasFDerivAt_fst (𝕜 := ℝ)))
  have h := (a.clm_apply b).fderiv
  have h' := (hg.hasFDerivAt.clm_apply (hasFDerivAt_const (ξ x.1) x.2)).fderiv
  erw [h, h']
  simp

def movingField (a : B) (ξ : B → L) (x : B × E) : B × E :=
  (a, F.τ x.2 (ξ x.1))

theorem derivative_moving (hx : x.2 ∈ F.U) (a : B) {ξ : B → L}
    (hξ : DifferentiableAt ℝ ξ x.1) (v : B × E) :
    fderiv ℝ (F.movingField a ξ) x v =
      (0, F.τ x.2 (fderiv ℝ ξ x.1 v.1) +
        fderiv ℝ (F.field (ξ x.1)) x.2 v.2) := by
  have h := (F.smooth _ hx).comp x (differentiableAt_snd (𝕜 := ℝ))
  have h' := hξ.comp x (differentiableAt_fst (𝕜 := ℝ))
  have hp := ((hasFDerivAt_const a x (𝕜 := ℝ)).prodMk
    (h.clm_apply h').hasFDerivAt).fderiv
  unfold movingField
  erw [hp]
  exact Prod.ext rfl (moving (F.smooth _ hx) hξ v)

theorem moving_bracket (hx : x.2 ∈ F.U) (a b : B) {ξ η : B → L}
    (hξ : DifferentiableAt ℝ ξ x.1) (hη : DifferentiableAt ℝ η x.1) :
    lieBracket ℝ (F.movingField a ξ) (F.movingField b η) x =
      (0, F.τ x.2 (fderiv ℝ η x.1 a - fderiv ℝ ξ x.1 b + C (ξ x.1) (η x.1))) := by
  rw [lieBracket, F.derivative_moving hx b hη, F.derivative_moving hx a hξ, map_add, map_sub]
  have h := F.lie hx (ξ x.1) (η x.1)
  change fderiv ℝ (F.field (η x.1)) x.2 (F.τ x.2 (ξ x.1)) -
    fderiv ℝ (F.field (ξ x.1)) x.2 (F.τ x.2 (η x.1)) =
      F.τ x.2 (C (ξ x.1) (η x.1)) at h
  simp only [movingField, Prod.mk_sub_mk, sub_self, ← h]
  congr 1
  abel

variable (A : B → B →L[ℝ] L)

def horizontal (a : B) := F.movingField a (fun s => A s a)

def curvature (C : L → L → L) (A : B → B →L[ℝ] L) (s a b : B) :=
  fderiv ℝ (fun t => A t b) s a - fderiv ℝ (fun t => A t a) s b + C (A s a) (A s b)

theorem curvature_formula (hx : x.2 ∈ F.U) (ha : DifferentiableAt ℝ A x.1) (a b : B) :
    lieBracket ℝ (F.horizontal A a) (F.horizontal A b) x =
      (0, F.τ x.2 (curvature C A x.1 a b)) :=
  F.moving_bracket hx a b (ha.clm_apply (differentiableAt_const _))
    (ha.clm_apply (differentiableAt_const _))

/-- Parallelism and preservation of the infinitesimal action bundle.
Both identities use the very same lifted generator. -/
theorem parallel (hx : x.2 ∈ F.U) (ha : DifferentiableAt ℝ A x.1)
    {ξ : B → L} (hξ : DifferentiableAt ℝ ξ x.1) (a : B) :
    let η := fderiv ℝ ξ x.1 a + C (A x.1 a) (ξ x.1)
    lieBracket ℝ (F.horizontal A a) (F.movingField 0 ξ) x = (0, F.τ x.2 η) ∧
    fderiv ℝ (fun z : B × E => F.m z.2 (ξ z.1)) x (F.horizontal A a x) = F.m x.2 η := by
  constructor
  · unfold horizontal
    rw [F.moving_bracket hx a 0 (ha.clm_apply (differentiableAt_const _)) hξ, map_zero, sub_zero]
  · rw [moving ((F.mreg x.2 hx).differentiableAt (by simp)) hξ,
      F.hamiltonian _ hx, map_add, F.bracket _ hx, swap_two]
    simp only [horizontal, movingField, neg_neg]

/-- The one-form paired against the principal potential. -/
def potential (x : B × E) : (B × E) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
    ((F.m x.2).comp ((A x.1).comp (ContinuousLinearMap.fst ℝ B E)))

theorem smooth_potential (hx : x.2 ∈ F.U) (ha : ContDiffAt ℝ ∞ A x.1) :
    ContDiffAt ℝ ∞ (F.potential A) x := by
  let t : ((B × E) →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (B × E) [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingletonLIE 0
  have hs := ((F.mreg _ hx).comp x contDiffAt_snd).clm_comp
    ((ha.comp x contDiffAt_fst).clm_comp (contDiffAt_const (c := ContinuousLinearMap.fst ℝ B E)))
  exact t.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp x hs

theorem ext_potential (hx : x.2 ∈ F.U) (ha : ContDiffAt ℝ ∞ A x.1) (u v : B × E) :
    extDeriv (F.potential A) x ![u,v] =
      fderiv ℝ (fun z : B × E => F.m z.2 (A z.1 v.1)) x u -
      fderiv ℝ (fun z : B × E => F.m z.2 (A z.1 u.1)) x v := by
  rw [extDeriv_apply ((F.smooth_potential A hx ha).differentiableAt (by simp)), Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, sub_eq_add_neg]
  rfl

/-- Local expression of the coupling form of Proposition 4.24. -/
def coupled (x : B × E) : TwoForm (B × E) :=
  (F.W x.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ B E) -
    extDeriv (F.potential A) x

theorem coupled_eval (x u v : B × E) :
    F.coupled A x ![u,v] = F.W x.2 ![u.2,v.2] - extDeriv (F.potential A) x ![u,v] := by
  have h : Prod.snd ∘ ![u,v] = ![u.2,v.2] := by funext i; fin_cases i <;> rfl
  rw [← h]
  rfl

theorem coupled_vertical (hx : x.2 ∈ F.U) (ha : ContDiffAt ℝ ∞ A x.1) (u v : E) :
    F.coupled A x ![(0,u),(0,v)] = F.W x.2 ![u,v] := by
  rw [F.coupled_eval]
  change F.W x.2 ![u,v] - extDeriv (F.potential A) x ![(0,u),(0,v)] = _
  rw [F.ext_potential A hx ha]
  simp

theorem coupled_mixed (hx : x.2 ∈ F.U) (ha : ContDiffAt ℝ ∞ A x.1) (a : B) (v : E) :
    F.coupled A x ![F.horizontal A a x,(0,v)] = 0 := by
  rw [F.coupled_eval]
  change F.W x.2 ![F.τ x.2 (A x.1 a),v] -
    extDeriv (F.potential A) x ![F.horizontal A a x,(0,v)] = _
  rw [F.ext_potential A hx ha]
  have hm := (F.mreg _ hx).differentiableAt (by simp)
  have h₁ := (ha.differentiableAt (by simp)).clm_apply (differentiableAt_const (c := a))
  simp only [horizontal, movingField, map_zero, fderiv_fun_const]
  rw [moving hm h₁, F.hamiltonian _ hx]
  simp

/-- On an actual horizontal pair the potential is the negative
curvature pairing. No undetermined additive function is introduced. -/
theorem horizontal_formula (hx : x.2 ∈ F.U) (ha : ContDiffAt ℝ ∞ A x.1) (a b : B) :
    F.coupled A x ![F.horizontal A a x,F.horizontal A b x] =
      -F.m x.2 (curvature C A x.1 a b) := by
  rw [F.coupled_eval]
  change F.W x.2 ![F.τ x.2 (A x.1 a),F.τ x.2 (A x.1 b)] -
    extDeriv (F.potential A) x ![F.horizontal A a x,F.horizontal A b x] = _
  rw [F.ext_potential A hx ha]
  have hd := ha.differentiableAt (by simp)
  have h₁ := (F.parallel A hx hd (hd.clm_apply (differentiableAt_const (c := b))) a).2
  have h₂ := (F.parallel A hx hd (hd.clm_apply (differentiableAt_const (c := a))) b).2
  change _ - (fderiv ℝ (fun z : B × E => F.m z.2 (A z.1 b)) x (F.horizontal A a x) -
    fderiv ℝ (fun z : B × E => F.m z.2 (A z.1 a)) x (F.horizontal A b x)) = _
  rw [h₁,h₂]
  simp only [curvature, map_add, map_sub, F.bracket _ hx]
  rw [swap_two (F.W x.2) (F.τ x.2 (A x.1 b))]
  ring

theorem zeta_zero (hx : x.2 ∈ F.U) (ha : ContDiffAt ℝ ∞ A x.1)
    (ζ : B → TwoForm B)
    (he : ∀ a b, F.coupled A x ![F.horizontal A a x,F.horizontal A b x] =
      -F.m x.2 (curvature C A x.1 a b) + ζ x.1 ![a,b]) :
    ζ x.1 = 0 := by
  ext v
  have h := he (v 0) (v 1)
  rw [F.horizontal_formula A hx ha, eq_comm, add_eq_left] at h
  have hv : ![v 0,v 1] = v := by funext i; fin_cases i <;> rfl
  rw [hv] at h
  exact h

theorem coupled_closed (hx : x.2 ∈ F.U) (ha : ContDiffAt ℝ ∞ A x.1) :
    extDeriv (F.coupled A) x = 0 := by
  let W (z : B × E) := (F.W z.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ B E)
  let α := F.potential A
  have hα : ContDiffAt ℝ ∞ α x := F.smooth_potential A hx ha
  have hW : DifferentiableAt ℝ W x :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (ι := Fin 2) (F := ℝ) (ContinuousLinearMap.snd ℝ B E)).differentiableAt.comp x
        ((F.regular _ hx).comp x differentiableAt_snd)
  have hD : DifferentiableAt ℝ (extDeriv α) x :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (B × E) ℝ (n := 1)).differentiableAt.comp x
      ((hα.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)
  have hc : extDeriv W x = 0 := by
    have h := extDeriv_pullback (f := Prod.snd (α := B) (β := E)) (x := x)
      (F.regular _ hx) (contDiffAt_snd (n := ∞)) (by simp)
    simp only [fderiv_snd, F.closed _ hx] at h
    exact h.trans (by ext v; rfl)
  have he : F.coupled A = W + (-1 : ℝ) • extDeriv α := by
    funext z
    simp only [coupled, W, α, Pi.add_apply, Pi.neg_apply, neg_smul, one_smul, sub_eq_add_neg]
  rw [he, extDeriv_add hW (hD.const_smul _), hc, extDeriv_smul,
    extDeriv_extDeriv_apply hα (by simp), smul_zero, zero_add]

section Reference

variable {K Y : Type*} [Group K] [TopologicalSpace K] [ChartedSpace L K]
    [TopologicalSpace Y] [ChartedSpace E Y] [MulAction K Y]
    [IsManifold 𝓘(ℝ,E) ∞ Y] (M : HamiltonianAction K L Y E)
    (e : OpenPartialHomeomorph Y E)
    (ce : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e e.source)
    (ci : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target)

def chartField (K L : Type*) [Group K] [TopologicalSpace K] [MulAction K Y]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [ChartedSpace L K]
    (e : OpenPartialHomeomorph Y E) (z : E) : L →L[ℝ] E :=
  (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e (e.symm z)).comp
    (fundamental K L E (e.symm z))

omit [IsManifold 𝓘(ℝ,E) ∞ Y] in
include ce ci in
theorem chart_inverse (z : E) (hz : z ∈ e.target) (v : E) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm z (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e (e.symm z) v) = v := by
  have hy := e.map_target hz
  have h : e.symm ∘ e =ᶠ[𝓝 (e.symm z)] id :=
    (e.open_source.eventually_mem hy).mono fun _ hh => e.left_inv hh
  have hm := h.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))
  have hd := (ce.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have ht := e.map_source hy
  have hi := (ci.contMDiffAt (e.open_target.mem_nhds ht)).mdifferentiableAt (by simp)
  rw [mfderiv_comp _ hi hd, mfderiv_id] at hm
  let r (t : E) : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm t
  have hh : r (e (e.symm z)) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e (e.symm z) v) = v :=
    DFunLike.congr_fun hm v
  rw [e.right_inv hz] at hh
  exact hh

/-- The two differential identities needed above follow in any
symplectic chart from the global moment map. This construction also
applies verbatim to the Haar-normalized action. -/
def ofChart (M : HamiltonianAction K L Y E) (e : OpenPartialHomeomorph Y E)
    (ce : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e e.source)
    (ci : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target)
    (W : E → TwoForm E)
    (hW : ∀ z ∈ e.target, ∀ v w : E, W z ![v,w] = M.form (e.symm z)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm z v) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm z w))
    (hr : ∀ z ∈ e.target, DifferentiableAt ℝ W z)
    (hc : ∀ z ∈ e.target, extDeriv W z = 0)
    (hn : ∀ z ∈ e.target, ∀ a b, (∀ v, W z ![a,v] = W z ![b,v]) → a = b)
    (ht : ∀ z ∈ e.target, DifferentiableAt ℝ (chartField K L e) z)
    (ho : ∀ y : Y, MDifferentiableAt 𝓘(ℝ,L) 𝓘(ℝ,E) (fun g : K => g⁻¹ • y) 1)
    (ha : ∀ b : L, MDifferentiableAt 𝓘(ℝ,L) 𝓘(ℝ,L) (fun g : K => adjoint L g b) 1) :
    FiberFrame L E (commutator K) where
  U := e.target
  uopen := e.open_target
  W := W
  regular := hr
  closed := hc
  nonsingular := hn
  τ := chartField K L e
  smooth := ht
  m := M.μ ∘ e.symm
  mreg z hz := contMDiffAt_iff_contDiffAt.mp
    ((M.smooth _).comp z (ci.contMDiffAt (e.open_target.mem_nhds hz)))
  hamiltonian z hz a v := by
    have hh : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun y => M.μ y a) :=
      (M.smooth.clm_apply contMDiff_const).mdifferentiable (by simp)
    have hd := (ci.contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
    have h := mfderiv_comp z (hh (e.symm z)) hd
    rw [mfderiv_eq_fderiv] at h
    refine (DFunLike.congr_fun h v).trans ((M.moment (e.symm z) a _).trans ?_)
    rw [hW z hz]
    exact congrArg (fun u => -M.form (e.symm z) u
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm z v)) (chart_inverse e ce ci z hz _).symm
  bracket z hz a b := by
    rw [hW z hz]
    refine (M.bracket (e.symm z) a b (ho _) (ha _)).trans ?_
    exact congrArg₂ (fun u v => M.form (e.symm z) u v)
      (chart_inverse e ce ci z hz _).symm (chart_inverse e ce ci z hz _).symm

end Reference

section Total
open HamiltonianAction

variable {K G P Q Y S : Type*} [Group K] [Group G] [MulAction K P] [MulAction G Q]
    [MulAction K Y] [MulAction G Y] [TopologicalSpace K] [ChartedSpace L K]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [ContinuousSMul K Y] [FiniteDimensional ℝ L]
    [IsManifold 𝓘(ℝ,E) 1 Y] (M : HamiltonianAction K L Y E)
    (R : Reduction K G P Q Y S) (o : Y) (r : B → P) (e : OpenPartialHomeomorph Y E)
    (D : FiberFrame L E (commutator K))

/-- In the chart of `ofChart (M.normalized o)` the coefficient identity
`hm` is reflexive. Equality of curvature generators is required only in
the space of vector fields, so the lift can be altered by any kernel term. -/
theorem coupled_comoment (hm : D.m = (M.normalized o).μ ∘ e.symm)
    (hx : x.2 ∈ D.U) (ha : ContDiffAt ℝ ∞ A x.1) (a b : B) (ξ : Lifts K P L)
    (hξ : fields K P L Y E ξ (r x.1) = action K L Y E (curvature (commutator K) A x.1 a b)) :
    D.coupled A x ![D.horizontal A a x,D.horizontal A b x] =
      -M.comoment R o ((fields K P L Y E).rangeRestrict ξ)
        (point G (R.embed (r x.1)) (e.symm x.2)) := by
  have h : (action K L Y E).rangeRestrict (ξ.val (r x.1)) =
      (action K L Y E).rangeRestrict (curvature (commutator K) A x.1 a b) :=
    Subtype.ext hξ
  rw [D.horizontal_formula A hx ha, hm, Function.comp_apply, M.comoment_apply,
    ← M.effective_apply, ← M.effective_apply, h]

/-- The derivative of the descended function along the horizontal lift
is the comoment of the horizontal bracket in this local frame. -/
theorem parallel_comoment (hm : D.m = (M.normalized o).μ ∘ e.symm)
    (hx : x.2 ∈ D.U) (ha : DifferentiableAt ℝ A x.1)
    (a : B) (ξ : Lifts K P L) (hξ : DifferentiableAt ℝ (ξ.val ∘ r) x.1) :
    let η := fderiv ℝ (ξ.val ∘ r) x.1 a + commutator K (A x.1 a) (ξ.val (r x.1))
    lieBracket ℝ (D.horizontal A a) (D.movingField 0 (ξ.val ∘ r)) x = (0,D.τ x.2 η) ∧
      fderiv ℝ (fun z : B × E => M.comoment R o ((fields K P L Y E).rangeRestrict ξ)
        (point G (R.embed (r z.1)) (e.symm z.2))) x (D.horizontal A a x) =
          M.effective o (e.symm x.2) ((action K L Y E).rangeRestrict η) := by
  have h := D.parallel A hx ha hξ a
  simp only [hm, Function.comp_apply] at h
  simp only [M.comoment_apply, M.effective_apply]
  exact h

end Total

end FiberFrame
end NonlinearBKNMorphism.Coupling.Associated
