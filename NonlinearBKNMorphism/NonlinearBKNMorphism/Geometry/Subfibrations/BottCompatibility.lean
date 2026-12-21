import NonlinearBKNMorphism.Geometry.Subfibrations.BottCoefficients
import NonlinearBKNMorphism.Geometry.Subfibrations.BottSection

/-!
The bracket and the adapted-coordinate formula give precisely the same
vertical (1,0) vector for any differentiable germ in the tangent image.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Subfibrations

open Linearization Linearization.Curved Graphs
open NzLean.ComplexGeometry.AssociatedBundle

set_option maxHeartbeats 900000

universe u v w z t d
variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)

variable {E : Type d} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {T : Type t} [TopologicalSpace T] [ChartedSpace E T]
    {D : QuotientDbar P}

local notation "IE" => 𝓘(ℝ,E)

namespace ImmersedFamily

variable {F : ImmersedFamily (dolbeaultJ P D) E T}
    {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
    [IsScalarTower ℝ ℂ G]

variable {R : Type u} [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedSpace ℂ R]
    [IsScalarTower ℝ ℂ R]

local notation "IR" => 𝓘(ℝ,R)



open Bott
local notation "L" => B × V
local notation "ii" => Complex.I

namespace FamilyChart
variable (a : F.FamilyChart R) (C : ProductChart P G) {y : R}

local notation "x₀" => a.c.symm y
local notation "o₀" => F.u (a.c.symm y)


theorem dbar_isBott [FiniteDimensional ℝ R]
    (hu : ∀ t v, F.du t (ii • v) = (dolbeaultJ P D).J (F.u t) (F.du t v))
    (hy : y ∈ a.domain C) {Z : ∀ t, P.T10 (F.u t)}
    (hd : MDifferentiableAt IE IX (F.realPart o₀ Z) x₀)
    (ht : ∀ᶠ t in 𝓝 x₀, Z t ∈ F.tangent10 t) (w : R) :
    DifferentiableAt ℝ (a.readSection C Z) y ∧
      F.IsBott Z x₀ (a.back y w) (a.dbar C hy Z w) := by
  obtain ⟨b,hb,hv,hr,hi,hf⟩ := a.moving C hy hd ht
  have hu' : ContDiffAt ℝ 2 (a.fiber C) y := (a.smooth_fiber C hy).of_le (by simp)
  have he : DifferentiableAt ℝ (pushed (a.fiber C) b) y :=
    ((hu'.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).clm_apply hb
  refine ⟨he.congr_of_eventuallyEq hf.symm,?_⟩
  have hg := Relative.gamma_smooth D C a.s hy.2 (a.maps _ (a.c.map_target hy.1)) (a.p w)
  rw [a.base hy.1] at hg
  have hn := (a.open_domain C).eventually_mem hy
  have hk := verticalDbar_pushed hu' (hg.differentiableAt (by simp))
    (hn.mono fun _ h => a.vertical_I C h) (hn.mono fun _ h => a.pseudo C hu h w) hb hv hf
  let v := mixed b y w
  have hv' : a.p v = 0 := mixed_vertical hb hv w
  let c : (F.π x₀).ker := ⟨a.back y v,(a.vertical hy.1 v).mpr hv'⟩
  have hco : a.dbar C hy Z w = F.vertical10 x₀ c := by
    apply (C.frame hy.2).injective
    rw [dbar,LinearEquiv.apply_symm_apply]
    exact hk.trans (a.read_push C hy v hv').symm
  rw [hco]
  let U := a.ambient o₀
  have h : y ∈ a.window o₀ := ⟨hy.1,mem_chart_source L o₀⟩
  have hp : ∀ᶠ q in 𝓝 y, ∀ v, fderiv ℝ U q (ii • v) =
      Jmatrix D o₀ (U q) (fderiv ℝ U q v) :=
    ((a.open_window o₀).eventually_mem h).mono fun _ hq => a.ambient_pseudo o₀ hu hq
  intro Y H hY hw hH
  have ht' := projected_pushed (a.ambient_smooth o₀ h)
    ((Jmatrix_smooth D o₀).differentiableAt (by simp)) (Jmatrix_sq D o₀)
    hY ((a.ambient_deriv o₀ h w).trans hw) hH hp hb
  refine (a.bracketField_eq hy.1 w Y H hd).trans
    (Eq.trans ?_ (ht'.trans (a.ambient_deriv o₀ h v)))
  unfold projected along
  rw [hr.fderiv_eq,hi.fderiv_eq,hr.eq_of_nhds,hi.eq_of_nhds]
  rfl

end FamilyChart

variable (F) [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 T]

theorem pullDbar_isBott
    (cover : ∀ x, ∃ C : ProductChart P G, F.u x ∈ C.c.source)
    (hu : ∀ t v, F.du t (ii • v) = (dolbeaultJ P D).J (F.u t) (F.du t v))
    {x : T} {Z : ∀ t, P.T10 (F.u t)}
    (hd : MDifferentiableAt IE IX (F.realPart (F.u x) Z) x)
    (ht : ∀ᶠ t in 𝓝 x, Z t ∈ F.tangent10 t) (v : E) :
    F.IsBott Z x v (F.pullDbar cover Z x v) := by
  let _ : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  obtain ⟨a,ha⟩ := F.family_chart x
  obtain ⟨y,hy,rfl⟩ : ∃ y, y ∈ a.c.target ∧ a.c.symm y = x :=
    ⟨a.c x,a.c.map_source ha,a.c.left_inv ha⟩
  obtain ⟨w,rfl⟩ := (a.left hy).surjective v
  obtain ⟨C,hC⟩ := cover (a.c.symm y)
  have hc : y ∈ a.domain C := ⟨hy,hC⟩
  obtain ⟨he,hb⟩ := a.dbar_isBott C hu hc hd ht w
  rw [← FamilyChart.pullDbar_eq F C cover hu a hc he]
  exact hb

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
