import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic

/-!
# Reconstructing a local lift from a projective frame

For a basis and the sum of its members, pointwise projective agreement
forces one common scalar.  For varying maps, lift the basis first and
read the coordinates of the last lifted vector in that moving basis.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy

open Filter
open scoped Topology

variable {I : Type} [Fintype I]

local notation "E" => (I → ℂ)
local notation "EndE" => ((I → ℂ) →L[ℂ] (I → ℂ))

private theorem scale_columns (b : Module.Basis I ℂ E) (S : E ≃ₗ[ℂ] E)
    {u : I → E} {a : ℂ} (hi : ∀ i, ∃ c : ℂ, u i = c • S (b i))
    (hs : ∑ i, u i = a • S (∑ i, b i)) :
    ∀ i, u i = a • S (b i) := by
  classical
  choose c hc using hi
  intro i
  have he := congrArg (fun w => b.equivFun (S.symm w) i) hs
  simp [map_sum,hc,map_smul,Finsupp.single_apply] at he
  rw [hc,he]

/-- A basis and its sum determine the projective transformation. -/
theorem proportional_frame (b : Module.Basis I ℂ E) (R S : E ≃ₗ[ℂ] E)
    (hi : ∀ i, ∃ a : ℂ, a ≠ 0 ∧ R (b i) = a • S (b i))
    (hs : ∃ a : ℂ, a ≠ 0 ∧ R (∑ i, b i) = a • S (∑ i, b i)) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ v, R v = a • S v := by
  obtain ⟨a,ha,hs⟩ := hs
  rw [map_sum] at hs
  have hu := scale_columns b S (u := fun i => R (b i))
    (fun i => (hi i).imp fun _ h => h.2) hs
  have he : R.toLinearMap = a • S.toLinearMap := b.ext hu
  exact ⟨a,ha,fun v => DFunLike.congr_fun he v⟩

private def assemble (b : Module.Basis I ℂ E) : (I → E) →L[ℂ] EndE :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => (b.constr ℂ f).toContinuousLinearMap
      map_add' := by intro f g; rw [map_add]; rfl
      map_smul' := by intro a f; rw [map_smul]; rfl }

private theorem assemble_basis (b : Module.Basis I ℂ E) (f : I → E) (i : I) :
    assemble b f (b i) = f i :=
  b.constr_basis ℂ f i

private theorem assemble_apply (b : Module.Basis I ℂ E) (f : I → E) (v : E) :
    assemble b f v = ∑ i, b.equivFun v i • f i :=
  b.constr_apply_fintype ℂ f v

private theorem unit_columns (b : Module.Basis I ℂ E) (R : E ≃ₗ[ℂ] E)
    (A : EndE) (h : ∀ i, ∃ a : ℂ, a ≠ 0 ∧ A (b i) = a • R (b i)) :
    IsUnit A := by
  choose a ha he using h
  have hs : Function.Surjective A := by
    intro v
    refine ⟨∑ i, (b.repr (R.symm v) i / a i) • b i, ?_⟩
    calc
      _ = R (∑ i, b.repr (R.symm v) i • b i) := by
        rw [map_sum,map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul,map_smul,he,smul_smul,div_mul_cancel₀ _ (ha i)]
      _ = v := by rw [b.sum_repr,R.apply_symm_apply]
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨(LinearMap.injective_iff_surjective (f := A.toLinearMap)).mpr hs,hs⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- If all members of a projective frame have differentiable local lifts,
then the projective transformation itself has a differentiable local lift. -/
theorem localLift_frame (b : Module.Basis I ℂ E) (R : X → E ≃ₗ[ℂ] E) (x : X)
    (f : I → X → E) (f₀ : X → E)
    (df : ∀ i, DifferentiableAt ℂ (f i) x) (d₀ : DifferentiableAt ℂ f₀ x)
    (hi : ∀ i, ∀ᶠ t in 𝓝 x, ∃ a : ℂ, a ≠ 0 ∧ f i t = a • R t (b i))
    (hs : ∀ᶠ t in 𝓝 x, ∃ a : ℂ, a ≠ 0 ∧ f₀ t = a • R t (∑ i, b i)) :
    ∃ M : X → E ≃ₗ[ℂ] E,
      DifferentiableAt ℂ (fun t => (M t).toLinearMap.toContinuousLinearMap) x ∧
      ∀ᶠ t in 𝓝 x, ∃ a : ℂ, a ≠ 0 ∧ ∀ v, M t v = a • R t v := by
  classical
  let A (t : X) := assemble b (fun i => f i t)
  have hA (t : X) (i : I) : A t (b i) = f i t := assemble_basis _ _ _
  have hu : ∀ᶠ t in 𝓝 x, IsUnit (A t) := by
    filter_upwards [eventually_all.mpr hi] with t ht
    exact unit_columns b (R t) (A t) (by simpa only [hA])
  have dA : DifferentiableAt ℂ A x := (assemble b).differentiableAt.comp x
    (show DifferentiableAt ℂ (fun t i => f i t) x from differentiableAt_pi.mpr df)
  let z (t : X) := Ring.inverse (A t) (f₀ t)
  have dz : DifferentiableAt ℂ z x :=
    ((differentiableAt_inverse (𝕜 := ℂ) hu.self_of_nhds).comp x dA).clm_apply d₀
  let B (t : X) := assemble b (fun i => b.equivFun (z t) i • f i t)
  have dB : DifferentiableAt ℂ B x := by
    have db := b.equivFun.toContinuousLinearEquiv.differentiableAt.comp x dz
    exact (assemble b).differentiableAt.comp x
      (show DifferentiableAt ℂ (fun t i => b.equivFun (z t) i • f i t) x from
        differentiableAt_pi.mpr fun i => ((differentiableAt_pi.mp db) i).smul (df i))
  have hB : ∀ᶠ t in 𝓝 x, ∃ a : ℂ, a ≠ 0 ∧ ∀ v, B t v = a • R t v := by
    filter_upwards [eventually_all.mpr hi,hs,hu] with t ht h₀ hA'
    obtain ⟨a,ha,he⟩ := h₀
    have hz : A t (z t) = f₀ t := DFunLike.congr_fun (Ring.mul_inverse_cancel (A t) hA') (f₀ t)
    have es : ∑ i, (b.equivFun (z t) i • f i t) = a • R t (∑ i, b i) :=
      (assemble_apply _ _ _).symm.trans (hz.trans he)
    have hc := scale_columns b (R t) (u := fun i => b.equivFun (z t) i • f i t) (by
      intro i
      obtain ⟨c,_,h⟩ := ht i
      exact ⟨b.equivFun (z t) i * c,by rw [h,smul_smul]⟩) es
    have e : (B t).toLinearMap = a • (R t).toLinearMap :=
      b.ext fun i => (assemble_basis _ _ i).trans (hc i)
    exact ⟨a,ha,fun v => DFunLike.congr_fun e v⟩
  let M (t : X) : E ≃ₗ[ℂ] E :=
    if h : Function.Bijective (B t) then LinearEquiv.ofBijective (B t).toLinearMap h
    else LinearEquiv.refl ℂ E
  have hm : (fun t => (M t).toLinearMap.toContinuousLinearMap) =ᶠ[𝓝 x] B := by
    filter_upwards [hB] with t ht
    obtain ⟨a,ha,h⟩ := ht
    have hb := ContinuousLinearMap.isUnit_iff_bijective.mp
      (unit_columns b (R t) (B t) fun i => ⟨a,ha,h _⟩)
    simp only [M,dite_eq_left hb]
    rfl
  refine ⟨M,dB.congr_of_eventuallyEq hm,?_⟩
  filter_upwards [hm,hB] with t ht h
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,fun v => (DFunLike.congr_fun ht v).trans (h v)⟩

end NonlinearBKNMorphism.ProjectiveMonodromy
