import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveCharts

/-!
# The degree of a constant line in projective coordinates

A projective line independent of the base in each adapted chart has
a locally constant normalized affine representative. Its pullback of
the dual tautological curvature is the negative Chern form of the
compressed connection.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.ImmersedFamily.Projective.ProjectiveCharts

open Bochner MetricTensor MeasureTheory Coupling Coupling.Global Graphs.Hamiltonian Filter
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Definition216
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Vanishing
open Subbundles Subbundles.Projective537
open scoped Manifold Topology ContDiff InnerProductSpace LinearAlgebra.Projectivization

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

local instance chartLineBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

variable {C : AffineLines P m E} (D : ProjectiveCharts C) (j : ℂ →ₗᵢ[ℂ] E)

def constantLine (_ : S) : ℙ ℂ E :=
  Projectivization.mk ℂ (j 1) ((map_ne_zero_iff j j.injective).mpr one_ne_zero)

theorem compatible_line (ha : D.AdaptedTo (fun _ => j)) : D.Compatible (constantLine j) := by
  intro s y hy
  obtain ⟨a,he⟩ := ha s y hy 1
  unfold constantLine projectiveMap
  rw [projective_inclusion]
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨a,?_⟩
  rw [← map_smul,smul_eq_mul,mul_one]
  exact he

variable (ha : D.AdaptedTo (fun _ => j))

def linearSection : SmoothSection B V P.f :=
  D.lineSection (constantLine j) (D.compatible_line j ha)

local notation "u" => linearSection D j ha

theorem linear_constant (s : S) :
    C.lift s ((u).map s) ∘ (u).map =ᶠ[𝓝 s] fun _ => C.lift s ((u).map s) ((u).map s) := by
  filter_upwards [D.neighborhood s] with y hy
  have he : C.point s ((u).map y) = C.point s ((u).map s) :=
    (D.local_eq (D.compatible_line j ha) hy).trans
      (D.local_eq (D.compatible_line j ha) (D.center s)).symm
  simp only [AffineLines.lift, Function.comp_apply,he]

theorem linear_derivative (s : S) (v : B) :
    Coupling.Global.D X₀ E (C.lift s ((u).map s)) ((u).map s) (Sections.du u s v) = 0 := by
  have he := (D.linear_constant j ha s).mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,E))
  rw [mfderiv_comp s ((C.smooth_lift ((u).right s)).mdifferentiableAt (by simp))
    (((u).smooth s).mdifferentiableAt (by simp)), mfderiv_const] at he
  exact DFunLike.congr_fun he v

variable (K : S → Gauge B E) (hK : ∀ s, DifferentiableAt ℝ (K s) 0)
local notation "W" => (fun x => bilinear (Global.val (C.dual K) x))

include hK in
theorem linear_pullback (s : S) (a b : B) :
    sectionForm u W s a b = -firstChern (Projective537.induced (K s) j) 0 a b := by
  obtain ⟨hne,he⟩ := (C.reads ((u).right s)).self_of_nhds
  have hp : C.point s ((u).map s) = constantLine j s :=
    D.local_eq (D.compatible_line j ha) (D.center s)
  unfold constantLine at hp
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp (he.symm.trans hp)
  have hcn : c ≠ 0 := fun hz => hne (by rw [← hc,hz,zero_smul])
  have hr := chern_jet (K s) (hK s) ((map_ne_zero_iff j j.injective).mpr one_ne_zero)
    hcn a b 0 0 0 0
  simp only [smul_zero,zero_smul,zero_add] at hr
  have hn := Adapted.Line.curvature (OrthonormalBasis.singleton Unit ℂ) (K s) j (hK s) a b
  rw [OrthonormalBasis.singleton_apply] at hn
  have hw (t : B) : Coupling.Global.D X₀ B P.f ((u).map s) (Sections.du u s t) = t := Sections.du_right u P.smooth s t
  change Global.val (C.dual K) ((u).map s) ![Sections.du u s a,Sections.du u s b] = _
  erw [C.dual_eval K ((u).right s),hw,hw,D.linear_derivative j ha,D.linear_derivative j ha,← hc]
  exact hr.trans hn

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

include hK in
theorem linear_degree (hn : 0 < Module.finrank ℂ B) :
    wedgeDegree Ω hΩ (sectionForm u W) =
      -wedgeDegree Ω hΩ (fun s => firstChern (Projective537.induced (K s) j) 0) := by
  rw [wedgeDegree_eq_degree hΩ hn,wedgeDegree_eq_degree hΩ hn]
  simp only [Bochner.degree,contraction,D.linear_pullback j ha K hK,
    Finset.sum_neg_distrib,neg_div,integral_neg]

end NonlinearBKNMorphism.Subfibrations.ImmersedFamily.Projective.ProjectiveCharts
