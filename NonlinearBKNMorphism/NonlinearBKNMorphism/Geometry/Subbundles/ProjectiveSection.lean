import NonlinearBKNMorphism.Geometry.Subbundles.LineSectionDegree
import NonlinearBKNMorphism.Examples.ProjectiveAmbient
import NonlinearBKNMorphism.Examples.ProjectiveHomogeneous

/-!
# The section degree from a projective frame

The line is specified in the adapted frame by its projective point.
Every ambient representative along the section is a varying multiple of
the first unit vector. Its radial derivative disappears from the curvature.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subbundles.Adapted.Gauges

open Bochner MetricTensor MeasureTheory Coupling Coupling.Global Graphs.Hamiltonian Filter
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Definition216
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Vanishing
open Subfibrations.ImmersedFamily.Projective
open scoped Matrix Manifold Topology ContDiff InnerProductSpace LinearAlgebra.Projectivization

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
    {U Z E : Type*} [Unique U] [DecidableEq U] [Fintype Z] [DecidableEq Z]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

local instance projectiveBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

def firstAxis (e : OrthonormalBasis (U ⊕ Z) ℂ E) : ℂ →ₗᵢ[ℂ] E where
  toLinearMap := LinearMap.toSpanSingleton ℂ E (e (.inl default))
  norm_map' a := by
    change ‖a • e (.inl default)‖ = ‖a‖
    rw [norm_smul,e.norm_eq_one,mul_one]

omit [FiniteDimensional ℂ E] [DecidableEq U] [DecidableEq Z] in
theorem firstAxis_adapted (e : OrthonormalBasis (U ⊕ Z) ℂ E) (i : U) :
    firstAxis e (OrthonormalBasis.singleton U ℂ i) = e (.inl i) := by
  rw [Unique.eq_default i, OrthonormalBasis.singleton_apply]
  exact one_smul ℂ _

variable (u : SmoothSection B V P.f) (H : Gauges B S U Z)
    (e : S → OrthonormalBasis (U ⊕ Z) ℂ E)
    {ωX : Subfibrations.TwoForm (B × V) X}

local notation "K" => (fun s => H.projectiveGauge (e s) s)
local notation "W" => (fun x => bilinear (Global.val ωX x))
local notation "X₀" => B × V

def FirstPoint (p : S → X → ℙ ℂ E) : Prop :=
  ∀ s, ∀ᶠ y in 𝓝 s, p s (u.map y) =
    Projectivization.mk ℂ (e s (.inl default)) ((e s).orthonormal.ne_zero _)

variable (A : AmbientLines P (fun s => H.projectiveGauge (e s) s) ωX)

private theorem radial_section (hp : FirstPoint u e A.point) (s : S) :
    let v := e s (.inl default)
    let l := A.lift s (u.map s)
    (∃ c : ℂ, c ≠ 0 ∧ l (u.map s) = c • v) ∧
    ∀ a : B, ∃ r : ℂ, D X₀ E l (u.map s) (du u s a) = r • v := by
  let v := e s (.inl default)
  let l := A.lift s (u.map s)
  let L := ((innerSL ℂ v).smulRight v).restrictScalars ℝ
  have h : ∀ᶠ y in 𝓝 s, ∃ c : ℂ, c ≠ 0 ∧ l (u.map y) = c • v := by
    filter_upwards [hp s,(u.smooth s).continuousAt.eventually
      (A.reads s _ (u.right s))] with y hy hw
    obtain ⟨hne,he⟩ := hw
    obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp (he.symm.trans hy)
    exact ⟨c,fun hz => hne (by rw [← hc,hz,zero_smul]),hc.symm⟩
  refine ⟨h.self_of_nhds,?_⟩
  have ht : l ∘ u.map =ᶠ[𝓝 s] L ∘ (l ∘ u.map) := by
    filter_upwards [h] with y hy
    obtain ⟨c,_,hc⟩ := hy
    change l (u.map y) = ⟪v,l (u.map y)⟫_ℂ • v
    rw [hc,inner_smul_right,show ⟪v,v⟫_ℂ = 1 by simp [v,inner_self_eq_norm_sq_to_K],mul_one]
  have hl := (A.smooth s _ (u.right s)).mdifferentiableAt (by simp)
  have hu := (u.smooth s).mdifferentiableAt (by simp)
  have hd := ht.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,E))
  rw [mfderiv_comp s L.differentiableAt.mdifferentiableAt (hl.comp s hu),
    mfderiv_eq_fderiv,L.fderiv,mfderiv_comp s hl hu] at hd
  intro a
  exact ⟨⟪v,D X₀ E l (u.map s) (du u s a)⟫_ℂ,DFunLike.congr_fun hd a⟩

theorem point_pullback (hp : FirstPoint u e A.point) (s : S) (a b : B) :
    sectionForm u W s a b = -H.firstChern s a b := by
  obtain ⟨⟨c,hc,hv⟩,hd⟩ := radial_section u H e A hp s
  have h₁ (t : B) : D X₀ B P.f (u.map s) (du u s t) = t := du_right u P.smooth s t
  obtain ⟨r,hr⟩ := hd a
  obtain ⟨t,ht⟩ := hd b
  let v := e s (.inl default)
  have h₂ := Projective537.chern_jet (K s) (A.diff s) (z := v)
    ((e s).orthonormal.ne_zero _) hc a b 0 0 r t
  simp only [smul_zero,zero_add] at h₂
  have hc' := Line.curvature (OrthonormalBasis.singleton U ℂ) (K s) (firstAxis (e s))
    (A.diff s) a b
  rw [firstAxis_adapted, H.firstChern_induced _ _ _ (firstAxis_adapted (e s))] at hc'
  change Global.val ωX (u.map s) ![du u s a,du u s b] = _
  erw [A.curvature s _ (u.right s) (du u s a) (du u s b)]
  dsimp only
  erw [h₁,h₁,hv,hr,ht]
  exact h₂.trans hc'

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

theorem point_degree (hp : FirstPoint u e A.point) :
    Bochner.degree (wedgeVolume Ω hΩ) (unitaryFrame Ω hΩ) (sectionForm u W) =
      -H.degree Ω hΩ := by
  have h := point_pullback u H e A hp
  simp only [Bochner.degree,degree,contraction,h,Finset.sum_neg_distrib,neg_div,integral_neg]

theorem point_wedge_degree (hp : FirstPoint u e A.point) (hn : 0 < Module.finrank ℂ B) :
    wedgeDegree Ω hΩ (sectionForm u W) = -wedgeDegree Ω hΩ H.firstChern := by
  rw [wedgeDegree_eq_degree hΩ hn,← wedgeVolume_eq_metric,← H.degree_eq_wedge Ω hΩ hn]
  exact point_degree u H e A Ω hΩ hp

end NonlinearBKNMorphism.Subbundles.Adapted.Gauges
