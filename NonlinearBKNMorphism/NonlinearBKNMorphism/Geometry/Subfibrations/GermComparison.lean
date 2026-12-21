import NonlinearBKNMorphism.Geometry.Subfibrations.FiberCovariance

/-!
Change of target chart for the pullback Dolbeault derivative. Equality is
in the original vertical (1,0) space and holds for every differentiable
section germ, without assuming that its values are tangent.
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

open Linearization Linearization.Curved Graphs Variation
open NonlinearHodge.PaperGeometry.LocalDolbeault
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

namespace FamilyChart
variable (a : FamilyChart F R) (C : ProductChart P G) {y : R}


variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedSpace ℂ H]
    [IsScalarTower ℝ ℂ H] (L : ProductChart P H) {q : R × G}
local notation "IQ" => 𝓘(ℝ,R × G)

omit [IsScalarTower ℝ ℂ E]

section
omit [IsScalarTower ℝ ℂ R]

theorem center_frame (hc : y ∈ a.domain C) (hl : y ∈ a.domain L)
    (z : P.T10 (F.u (a.c.symm y))) :
    matrix (a.changed C L) y 0 (C.frame hc.2 z) = L.frame hl.2 z := by
  obtain ⟨hq,he⟩ := a.center C hc
  have h (x : X) (hx : a.vary C (y,0) = x) (hi : x ∈ C.c.source) (hj : x ∈ L.c.source)
      (b : P.T10 x) : matrix (a.changed C L) y 0 (C.frame hi b) = L.frame hj b := by
    subst x
    exact (a.matrix_frame C L hq hj _).trans (congrArg (L.frame hj)
      ((C.frame hi).symm_apply_apply b))
  exact h _ he hc.2 hl.2 z

theorem change_section (hc : y ∈ a.domain C) (hl : y ∈ a.domain L)
    (Z : ∀ t, P.T10 (F.u t)) :
    a.readSection L Z =ᶠ[𝓝 y] fun t => matrix (a.changed C L) t 0 (a.readSection C Z t) := by
  filter_upwards [(a.open_domain C).eventually_mem hc,(a.open_domain L).eventually_mem hl]
    with t h₁ h₂
  exact (a.center_frame C L h₁ h₂ (Z _)).symm

omit [IsScalarTower ℝ ℂ G] [IsScalarTower ℝ ℂ H] in
theorem changed_regular (hc : y ∈ a.domain C) (hl : y ∈ a.domain L) :
    ContDiffAt ℝ 2 (a.changed C L) (y,0) := by
  obtain ⟨hq,he⟩ := a.center C hc
  exact (a.changed_smooth C L hq (by rw [he]; exact hl.2)).of_le (by simp)

theorem change_differentiable (hc : y ∈ a.domain C) (hl : y ∈ a.domain L)
    {Z : ∀ t, P.T10 (F.u t)} (hZ : DifferentiableAt ℝ (a.readSection C Z) y) :
    DifferentiableAt ℝ (a.readSection L Z) y := by
  have hd : DifferentiableAt ℝ (fun t => (t,(0 : G))) y :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  have hm := (matrix_smooth (a.changed_regular C L hc hl)).comp y hd
  exact (hm.clm_apply hZ).congr_of_eventuallyEq (a.change_section C L hc hl Z)

end

omit [IsScalarTower ℝ ℂ G] [IsScalarTower ℝ ℂ R] in
theorem slice_regular (hc : y ∈ a.domain C) (w : R) :
    DifferentiableAt ℝ (fun z => Relative.gamma D C a.s (a.p w) (a.p y,z)) (a.fiber C y) := by
  have h := Relative.gamma_smooth D C a.s hc.2 (a.maps _ (a.c.map_target hc.1)) (a.p w)
  rw [a.base hc.1] at h
  have hd : DifferentiableAt ℝ (fun z => (a.p y,z)) (a.fiber C y) :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have he := (h.differentiableAt (by simp)).comp _ hd
  exact he

omit [IsScalarTower ℝ ℂ G] in
private theorem translate {f : G → G} {x : G} (h : DifferentiableAt ℝ f x) (v : G) :
    delta true (fun b => f (x+b)) 0 v = delta true f x v := by
  have he : DifferentiableAt ℝ f (x+0) := by simpa using h
  have hd := he.hasFDerivAt.comp (0 : G) ((hasFDerivAt_id _).const_add x)
  have hf : fderiv ℝ (fun b => f (x+b)) 0 = fderiv ℝ f x := by
    simpa only [Function.comp_def,add_zero,ContinuousLinearMap.comp_id] using hd.fderiv
  unfold delta
  rw [hf]

/-- Independence of the target coordinate. -/
theorem target_eq
    (hu : ∀ t v, F.du t (Complex.I • v) = (dolbeaultJ P D).J (F.u t) (F.du t v))
    (hc : y ∈ a.domain C) (hl : y ∈ a.domain L)
    {Z : ∀ t, P.T10 (F.u t)} (hZ : DifferentiableAt ℝ (a.readSection C Z) y) (w : R) :
    a.dbar L hl Z w = a.dbar C hc Z w := by
  let K := a.changed C L
  let γ := fun z => Relative.gamma D C a.s (a.p w) (a.p y,z)
  let Δ := fun z => Relative.gamma D L a.s (a.p w) (a.p y,z)
  let u := a.fiber C y
  obtain ⟨hq,he⟩ := a.center C hc
  have h₀ : K (y,0) = a.fiber L y := congrArg L.g he
  have hI : ∀ᶠ t in 𝓝 y, ∀ b, matrix K t 0 (Complex.I • b) = Complex.I • matrix K t 0 b := by
    filter_upwards [(a.open_domain C).eventually_mem hc,(a.open_domain L).eventually_mem hl]
      with t h₁ h₂ b
    obtain ⟨v,rfl⟩ := (C.frame h₁.2).surjective b
    unfold K
    rw [← map_smul,a.center_frame C L h₁ h₂,a.center_frame C L h₁ h₂,map_smul]
  have hγ : DifferentiableAt ℝ γ u := a.slice_regular C hc w
  have hδ : DifferentiableAt ℝ Δ (K (y,0)) := h₀.symm ▸ a.slice_regular L hl w
  have hγ' : DifferentiableAt ℝ (fun b => γ (u+b)) 0 := by
    have h : DifferentiableAt ℝ γ (u+0) := by simpa using hγ
    exact h.comp (0 : G) (differentiableAt_id.const_add _)
  have hrel : ∀ᶠ b in 𝓝 (0 : G), Δ (K (y,b)) = delta false K (y,b) (w,0) +
      matrix K y b (γ (u+b) - γ (u+0)) := by
    have ht : ContinuousAt (fun b : G => (y,b)) 0 :=
      by fun_prop
    have hL : a.vary C (y,0) ∈ L.c.source := by rw [he]; exact hl.2
    have hn := (a.vary_smooth C hq).continuousAt.eventually (L.c.open_source.eventually_mem hL)
    filter_upwards [ht.eventually ((a.tube_near C hq).and hn)] with b hb
    rw [add_zero,show γ u = delta false (a.fiber C) y w from (a.pseudo C hu hc w).symm]
    exact a.nonlinear C L hb.1 hb.2 w
  have hv := covariance (a.changed_regular C L hc hl) hI hγ' hδ hrel hZ
  have hs : matrix K y 0 (a.readSection C Z y) = a.readSection L Z y :=
    a.center_frame C L hc hl (Z _)
  have h' : delta false (fun t => matrix K t 0 (a.readSection C Z t)) y w =
      delta false (a.readSection L Z) y w := by
    unfold delta
    rw [(a.change_section C L hc hl Z).fderiv_eq]
  change delta false (fun t => matrix K t 0 (a.readSection C Z t)) y w -
    delta true Δ (K (y,0)) (matrix K y 0 (a.readSection C Z y)) =
    matrix K y 0 (delta false (a.readSection C Z) y w -
      delta true (fun b => γ (u+b)) 0 (a.readSection C Z y)) at hv
  rw [hs,h',h₀,translate hγ] at hv
  apply (L.frame hl.2).injective
  rw [← a.center_frame C L hc hl (a.dbar C hc Z w),dbar,dbar,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact hv

end FamilyChart
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
