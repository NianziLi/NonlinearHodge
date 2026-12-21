import NonlinearBKNMorphism.Geometry.Subbundles.AffineLines
import NonlinearBKNMorphism.Examples.ProjectiveDual

/-!
# Independence of the normalized representative

Every ambient lift gives the same dual form on the intrinsic affine
coordinates. In holomorphic frames the form is the actual first Chern
form of the dual tautological bundle.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.ImmersedFamily.Projective

open Filter Complex Coupling.Global Subbundles Subbundles.Projective537
open Subbundles.Projective537.Affine
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open scoped Topology Manifold ContDiff LinearAlgebra.Projectivization

universe v w z

variable {B V : Type} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ}

local notation "X₀" => B × V
local notation "W₀" => Model m
local notation "Fr" => Ambient m ≃ₗᵢ[ℂ] E


variable {K : S → Gauge B E} {Ω : Subfibrations.TwoForm (B × V) X}

namespace AffineLines

variable (C : AffineLines P m E)

private theorem normalized {s : S} {x : X} {l : X → E} (hx : P.f x = s)
    (hl : ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,E) ∞ l x)
    (hp : ∀ᶠ y in 𝓝 x, ∃ h : l y ≠ 0, C.point s y = Projectivization.mk ℂ (l y) h) :
    let e := C.frame s x
    index e (l x) ≠ 0 ∧
    C.lift s x x = e (Affine.representative (ratioCoord e (l x))) ∧
    ∀ v : X₀, D X₀ E (C.lift s x) x v =
      e (direction (fderiv ℝ (ratioCoord e) (l x) (D X₀ E l x v))) := by
  let e := C.frame s x
  obtain ⟨hne,he⟩ := hp.self_of_nhds
  have hw : index e (l x) ≠ 0 := (chart_source e _ hne).mp (he ▸ C.mem s x)
  have hr : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,W₀) ∞ (ratioCoord e) (l x) :=
    contMDiffAt_iff_contDiffAt.mpr ((ratio_smooth e _ hw).restrict_scalars ℝ)
  have h : affineChart e ∘ C.point s =ᶠ[𝓝 x] ratioCoord e ∘ l := by
    filter_upwards [hp] with y hy
    obtain ⟨hz,hy'⟩ := hy
    exact (congrArg (affineChart e) hy').trans (chart_read e _ hz)
  have hd := h.mfderiv_eq (I := 𝓘(ℝ,X₀)) (I' := 𝓘(ℝ,W₀))
  rw [mfderiv_comp x (hr.mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv] at hd
  refine ⟨hw,congrArg (realize e) h.eq_of_nhds,fun v => ?_⟩
  exact (C.lift_deriv hx v).trans (congrArg (fun z => e (direction z)) (DFunLike.congr_fun hd v))


set_option Elab.async false in
private theorem eval_eq (K : S → Gauge B E) (x : X) (l : X → E)
    (hl : ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,E) ∞ l x)
    (he : ∀ᶠ y in 𝓝 x, ∃ h : l y ≠ 0, C.point (P.f x) y = Projectivization.mk ℂ (l y) h)
    (hd : DifferentiableAt ℝ (K (P.f x)) 0) (a b : X₀) :
    val (C.dual K) x ![a,b] = chernForm ((-1 : ℝ) • coefficient (K (P.f x))) (0,l x)
      (D X₀ B P.f x a,D X₀ E l x a) (D X₀ B P.f x b,D X₀ E l x b) := by
  obtain ⟨hw,hv,h⟩ := C.normalized rfl hl he
  refine (C.dual_eval K (x := x) rfl a b).trans ?_
  rw [hv,h,h]
  exact ratio_curvature (C.frame (P.f x) x) (K (P.f x)) hd (l x) hw he.self_of_nhds.choose
    (D X₀ B P.f x a) (D X₀ B P.f x b) (D X₀ E l x a) (D X₀ E l x b)

theorem dual_eq (A : AmbientLines P K Ω) (hp : C.point = A.point) : C.dual K = Ω :=
  funext fun x => two_ext (A := X₀) fun a b =>
    (C.eval_eq K x (A.lift (P.f x) x) (A.smooth _ x rfl)
      (by rw [hp];exact A.reads _ x rfl) (A.diff _) a b).trans (A.curvature _ x rfl a b).symm

variable [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] {H : HolomorphicLines P K}

theorem dual_chern (T : H.Transitions) (hp : C.point = H.point) :
    C.dual K = T.atlas.c₁ := (C.dual_eq H.ambient hp).trans T.chern.symm

end AffineLines
end NonlinearBKNMorphism.Subfibrations.ImmersedFamily.Projective
