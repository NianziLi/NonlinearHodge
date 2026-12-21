import NonlinearBKNMorphism.Geometry.Correspondence.CompactLinearOrbit
import NonlinearBKNMorphism.Geometry.Correspondence.ProjectiveFlow
import NonlinearBKNMorphism.Geometry.Correspondence.RealGenerators

/-!
# From the differentiated action on sections to projective matrices

At each point one may compute a first derivative in any convenient
affine trivialization. The scalar connection term is common to all the
sections, so it cancels in the projective differential equation.
-/

noncomputable section
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles
open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow
open LinearSlice Filter Set
open scoped Manifold Topology

namespace NonlinearBKNMorphism.ProjectiveMonodromy

universe u
variable {I J : Type} [Fintype I] [Fintype J] {Y : ComplexManifold.{u}}
    {K : KahlerBase.{u}} {L : ReductiveOfKahlerType K}

/-- The infinitesimal operator on the hyperplane bundle preserves
holomorphic sections. Derivatives are taken along the given flow. -/
def Coordinates.SectionDerivative (c : Coordinates Y I) (p : ℂ → Y.carrier → Y.carrier) :
    Prop :=
  ∃ (U : Y.carrier → V I →L[ℂ] ℂ) (a : Y.carrier → ℂ),
    (∀ y, U y (c.lift y) ≠ 0) ∧
    ∀ s ∈ c.sections, ∃ r ∈ c.sections, ∀ y, HasDerivAt
      (fun t => s (p t y) / U y (c.lift (p t y)))
      ((r y + a y * s y) / U y (c.lift y)) 0

namespace Coordinates

local notation "E" => (J → ℂ)

private def sectionRows {c₀ : Type*} [AddCommGroup c₀] [Module ℂ c₀] (b : Module.Basis J ℂ c₀) (r : J → c₀) : E →ₗ[ℂ] E :=
  LinearMap.pi fun i => ∑ j, b.repr (r i) j • LinearMap.proj j

private theorem rows_eval {X : Type*} {S : Submodule ℂ (X → ℂ)} (b : Module.Basis J ℂ S)
    (r : J → S) (x : X) :
    sectionRows b r (fun j => (b j).val x) = fun i => (r i).val x := by
  funext i
  change (∑ j, (b.repr (r i) j) • (LinearMap.proj j : E →ₗ[ℂ] ℂ))
    (fun j => (b j).val x) = _
  let ev : S →ₗ[ℂ] ℂ := (LinearMap.proj x).comp S.subtype
  have h := congrArg ev (b.sum_repr (r i))
  simp only [map_sum,map_smul] at h
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply]
  exact h

private theorem exp_bijective (A : E →L[ℂ] E) : Function.Bijective ⇑(NormedSpace.exp A : E →L[ℂ] E) := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  apply ContinuousLinearMap.isUnit_iff_bijective.mp
  exact NormedSpace.isUnit_exp A

variable {c : Coordinates Y I} {p : ℂ → Y.carrier → Y.carrier}

theorem SectionDerivative.matrices (h : c.SectionDerivative p)
    (h₀ : ∀ y, p 0 y = y) (hm : ∀ s t y, p (s+t) y = p s (p t y))
    (hc : ∀ y, Continuous (fun t => p t y))
    (b : Module.Basis J ℂ c.sections) (t : ℂ) :
    ∃ R : E ≃ₗ[ℂ] E, ∀ y, ∃ a : ℂ, a ≠ 0 ∧
      R ((c.completeEmbedding b).lift y).ofLp =
        a • ((c.completeEmbedding b).lift (p t y)).ofLp := by
  obtain ⟨U,a,hu,hD⟩ := h
  choose r hr hd using fun i => hD _ (b i).property
  let q (i : J) : c.sections := ⟨r i,hr i⟩
  let A := (sectionRows b q).toContinuousLinearMap
  let M := NormedSpace.exp (t • A)
  refine ⟨LinearEquiv.ofBijective M.toLinearMap (exp_bijective _),fun y => ?_⟩
  let v := fun z i => (b i).val (p z y)
  have hv (z) : v z ≠ 0 := by
    intro he
    exact (c.completeEmbedding b).nonzero (p z y) (by ext j; exact congrFun he j)
  have hd' (z : ℂ) : ∃ f : ℂ → E, (∀ᶠ w in 𝓝 z, ∃ l : ℂ, l ≠ 0 ∧ f w = l • v w) ∧
      ∃ l : ℂ, HasDerivAt f (A (f z) + l • f z) z := by
    let x := p z y
    let d w := U x (c.lift (p w y))
    let f := fun w => (d w)⁻¹ • v w
    refine ⟨f,?_,a x,?_⟩
    · filter_upwards [(hc y).continuousAt.eventually
        ((c.open_nonzero (U x)).eventually_mem (hu x))] with w hw
      exact ⟨_,inv_ne_zero hw,rfl⟩
    · have hf (w : ℂ) (i : J) : f w i = (b i).val (p w y) / d w := by
        simp only [f,v,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
      have he : A (f z) = (d z)⁻¹ • (fun i => r i x) := by
        unfold f
        rw [map_smul]
        exact congrArg ((d z)⁻¹ • ·) (rows_eval b q x)
      rw [he]
      apply hasDerivAt_pi.mpr
      intro i
      have ht : HasDerivAt (fun w : ℂ => w - z) 1 z := (hasDerivAt_id' z).sub_const z
      have hd₀ := hd i x
      have hg := (hd₀.comp_of_eq z ht (sub_self z).symm)
      simp only [Function.comp_def,mul_one] at hg
      have hy (w : ℂ) : p (w-z) x = p w y := by rw [show x = p z y from rfl,← hm,sub_add_cancel]
      simp_rw [hy] at hg
      simp only [hf,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      convert hg using 1
      dsimp only [x,d]
      ring
  obtain ⟨l,hl,el⟩ := projective_flow A v hv hd' t
  have he : v 0 = ((c.completeEmbedding b).lift y).ofLp := by
    unfold v
    rw [h₀]
    rfl
  rw [he] at el
  exact ⟨l,hl,el⟩

end Coordinates
end NonlinearBKNMorphism.ProjectiveMonodromy
