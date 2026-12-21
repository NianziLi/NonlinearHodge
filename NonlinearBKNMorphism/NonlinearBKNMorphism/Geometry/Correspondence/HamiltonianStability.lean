import NonlinearBKNMorphism.Geometry.Correspondence.StableSections
import NonlinearBKNMorphism.Geometry.Correspondence.MixedPrimeIdentity
import NonlinearBKNMorphism.Geometry.Coupling.MomentBracket
import NonlinearBKNMorphism.Geometry.Correspondence.ConjugateIdentity

/-!
# Horizontal stability on the full Hamiltonian domain

For a domain containing all Hamiltonians, a smooth Hamiltonian law and
symplectic horizontal transport suffice for stability. A horizontal
derivative of any primitive is a primitive for the bracket. No choice
of constants, normalization or parallelism enters this calculation.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z l k p

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {m : FiberComoment B V P.f} {Ω : Subfibrations.TwoForm (B × V) X}

open Bochner GeometricData MeasureTheory

local instance hamDomBundleRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance hamDomBundleReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local instance hamDomBundleV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance hamDomMeasV : MeasurableSpace V := borel V
local instance hamDomMeasY : MeasurableSpace Y := borel Y
local instance hamDomBorelV : BorelSpace V := ⟨rfl⟩
local instance hamDomBorelY : BorelSpace Y := ⟨rfl⟩

open Subfibrations NonlinearBKNMorphism.Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232

set_option maxHeartbeats 900000

open SmoothMorphism Transgression MetricTensor

local notation "E₀" => B × V
local notation "IX" => 𝓘(ℝ,B × V)

/-- The Hamiltonians given by ordinary exactness on a single fiber.
There is no integral condition on this submodule. -/
def exactDomain (P : ComplexFiberBundleOver B V X S Y)
    (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f) (s : S) :
    Submodule ℝ ({x : X // P.f x = s} → B × V) where
  carrier := {ξ | (∀ x, D E₀ B P.f x.val (ξ x) = 0) ∧
    ∃ h : Y → ℝ, MDifferentiable 𝓘(ℝ,V) 𝓘(ℝ,ℝ) h ∧
      ∀ y, D V ℝ h y = (RealFiber.slice P g H s).contraction ξ y}
  zero_mem' := by
    refine ⟨fun _ => map_zero _,fun _ => 0,mdifferentiable_const,?_⟩
    intro y
    rw [map_zero]
    exact mfderiv_const
  add_mem' := by
    rintro ξ η ⟨hξ,q,hq,eq⟩ ⟨hη,r,hr,er⟩
    refine ⟨fun x => by rw [Pi.add_apply,map_add,hξ,hη,add_zero],q + r,hq.add hr,?_⟩
    intro y
    unfold D at *
    rw [mfderiv_add (hq y) (hr y),map_add,Pi.add_apply,eq,er]
    rfl
  smul_mem' := by
    rintro r ξ ⟨hξ,q,hq,eq⟩
    refine ⟨fun x => by rw [Pi.smul_apply,map_smul,hξ,smul_zero],r • q,?_,?_⟩
    · exact mdifferentiable_const.smul hq
    intro y
    unfold D at *
    rw [const_smul_mfderiv (hq y),map_smul,eq]
    rfl

theorem exactDomain_compact [CompactSpace Y] (s : S) :
    exactDomain P g H s = (RealFiber.slice P g H s).hamiltonians := by
  ext ξ
  exact ((RealFiber.slice P g H s).mem_hamiltonians ξ).symm

/-- A full Hamiltonian comoment has every smooth vector field
whose contraction on the fiber is exact in its domain. It is enough
to test smooth representatives near points of the chosen fiber. -/
def FullDomain (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
    (m : FiberComoment B V P.f) : Prop :=
  ∀ s (A : (x : X) → TangentSpace IX x),
    (∀ x, P.f x = s → ContMDiffAt IX ((IX).prod IX) ∞
      (fun y => (⟨y,A y⟩ : TangentBundle IX X)) x) →
    FiberComoment.along P.f A s ∈ exactDomain P g H s →
    FiberComoment.along P.f A s ∈ m.space s

theorem fullDomain_of_normalized (hp : IsProperMap P.f) (h : FiberNormalized P g H m) :
    FullDomain g H m := by
  intro s A _ ha
  let _ := RealFiber.compact P hp s
  rw [h.1]
  rwa [exactDomain_compact] at ha

theorem FullDomain.includes (h : FullDomain g H m) : IncludesHamiltonians P g H m := by
  rintro s A ha ⟨q,hq⟩
  let F := RealFiber.slice P g H s
  have hu (y : Y) := (hq _ (F.projects y)).1.mdifferentiableAt (by simp)
  have hf (y : Y) : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,E₀) F.incl y :=
    (F.smooth y).mdifferentiableAt (by simp)
  apply h s A (fun x hx => (ha x hx).1)
  refine ⟨fun x => (ha _ x.property).2,q ∘ F.incl,fun y => (hu y).comp y (hf y),?_⟩
  intro y
  unfold D
  rw [mfderiv_comp y (hu y) (hf y)]
  ext v
  exact (hq _ (F.projects y)).2 _ (F.vertical P.smooth y v)

theorem stable_of_full (full : IncludesHamiltonians P g H m)
    (hw : PreservesFiberForm g H) (law : RelativeLaw g m) : StableDomain (P := P) H m := by
  intro r a ξ ha x hx
  let T := horizontalAxis H r a
  let W := connectionTwo g H
  have hW : SmoothTwo W := connectionTwo_smooth g H
  have hc : MixedClosed E₀ B P.f W := hw.mixed_closed (connectionTwo_induces g H) hW
  have hl := law.canonical H r ξ ha
  have ht (y : X) (hy : P.f y ∈ (chartAt B r).source) :=
    horizontal_smooth (P := P) (K := H) hy a
  have hp (y : X) (hy : P.f y ∈ (chartAt B r).source) :
      D E₀ B (chartAt B r ∘ P.f) y (T y) = a := by
    have hm : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) (chartAt B r) (P.f y) :=
      (mdifferentiable_chart r).mdifferentiableAt hy
    have hm' := mfderiv_comp y hm ((P.smooth y).mdifferentiableAt (by simp))
    have hr : D E₀ B P.f y (T y) = baseAxis r a (P.f y) := H.right _ _
    refine (DFunLike.congr_fun hm' (T y)).trans ?_
    change D B B (chartAt B r) (P.f y) (D E₀ B P.f y (T y)) = a
    rw [hr]
    exact forward_chartInverse (chartAt B r) contMDiffOn_chart contMDiffOn_chart_symm
      _ hy a
  have he (y : X) (_ : P.f y ∈ (chartAt B r).source) (v : E₀) (hv : D E₀ B P.f y v = 0) :
      D E₀ ℝ (fun _ => (0 : ℝ)) y v = -Global.val W y ![T y,v] := by
    have hv' : Global.val W y ![T y,v] = 0 :=
      (connectionTwo_induces g H).orthogonal y _ ⟨v,hv⟩
    rw [hv',neg_zero]
    unfold D
    rw [mfderiv_const]; rfl
  have hv (y : X) (hy : P.f y ∈ (chartAt B r).source) : D E₀ B P.f y (ξ y) = 0 :=
    m.vertical (P.f y) _ (ha y hy).2 ⟨y,rfl⟩
  have hj (z : X) (hz : P.f z = P.f x) :
      D E₀ B P.f z (mlieBracket IX T ξ z) = 0 ∧
      ∀ v : E₀, D E₀ B P.f z v = 0 → D E₀ ℝ (fun y => D E₀ ℝ (m.value ξ) y (T y)) z v =
        -Global.val W z ![mlieBracket IX T ξ z,v] := by
    have hm : P.f z ∈ (chartAt B r).source := by rw [hz]; exact hx
    have hn := (P.smooth z).continuousAt.eventually ((chartAt B r).open_source.eventually_mem hm)
    exact hamiltonian_bracket (H := T) (Y := ξ) P.smooth hW hc hm
      (ht z hm) (ha z hm).1 (hn.mono hp) (hn.mono hv)
      (contMDiffAt_const (c := (0 : ℝ))) (hl z hm).1 (hn.mono he)
      (hn.mono (fun y hy => (hl y hy).2)) (extend_vertical H z)
  apply full
  · intro z hz
    have hm : P.f z ∈ (chartAt B r).source := by rw [hz]; exact hx
    let _ : IsManifold IX (minSmoothness ℝ 2) X := by
      simp [minSmoothness,show IsRCLikeNormedField ℝ from inferInstance]
      infer_instance
    let _ : IsManifold IX ((⊤ : ℕ∞) + 1) X := by simp; infer_instance
    exact ⟨(ht z hm).mlieBracket_vectorField (ha z hm).1
      (m := ⊤) (n := ⊤) (by simp [minSmoothness,show IsRCLikeNormedField ℝ from inferInstance]),
      (hj z hz).1⟩
  refine ⟨fun y => D E₀ ℝ (m.value ξ) y (T y),?_⟩
  intro z hz
  have hm : P.f z ∈ (chartAt B r).source := by rw [hz]; exact hx
  exact ⟨smooth_action_at (T := T) (hl z hm).1 (ht z hm),(hj z hz).2⟩

namespace AdaptedCoordinates.RealFormData

variable (r : RealFormData P θ)

def HasHamiltonians (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f) : Prop :=
  ∀ s, ∀ Z ∈ r.k s,
    (fun y : {x : X // P.f x = s} => ((realVertical P y.val (Z y)).val : B × V)) ∈
      exactDomain P g H s

theorem hasHamiltonians_iff [CompactSpace Y] :
    r.HasHamiltonians g H ↔ r.IsHamiltonian g H := by
  simp only [HasHamiltonians,IsHamiltonian,exactDomain_compact]

theorem domain_of_full (full : FullDomain g H m) (h : r.HasHamiltonians g H) :
    FiberDomain θ r.conjugate m := by
  apply fiberDomain_of_admissible
  intro x b y hy
  have hs := realGenerator_smooth (θ := θ) H r.smooth (P.f x) b
  refine ⟨hs y hy,full _ _ (fun z hz => hs z (hz.symm ▸ hy)) ?_⟩
  rw [along_realGenerator]
  exact h (P.f y) _ (r.intrinsic_mem _ _)

variable [PreconnectedSpace Y]
    (ha : RelativeLift (RealConnection.quotientPartial P H))
    (hd : Lifting (RealConnection.quotientDbar P H))
    (full : FullDomain g H m)
    (hm : r.HasHamiltonians g H)
    (hl : RelativeLaw g m) (he : Equivariant g m)
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (ho : SmoothTwo Ω) (hc : ClosedTwo Ω)

include ha hd full hm hl he ind ho hc in
/-- For Theorem 4.13 with the full Lie algebra, a closed inducing form
implies stability. The preserved subspace may be taken to be all real
holomorphic Hamiltonian generators. -/
theorem stable_full
    (hf : Linearization.RealChart.Flat (totalConnection P H θ r.conjugate r.smooth))
    (hg : PseudoFlat H θ) : StableOperators g H θ r.conjugate m :=
  ⟨r.relative ha hd,r.domain_of_full full hm,hl,
    stable_of_full full.includes (RestrictedMetric.preserves_of_closed P Ω ho hc ind) hl,he,hf,hg⟩

include ha hd full hm hl he ind ho hc in
theorem geometry_full (hp : m.Parallel H) : ComomentGeometry g H θ r.conjugate m Ω :=
  ⟨r.relative ha hd,r.domain_of_full full hm,hl,hp,he,ind,ho,hc⟩

include ha hd full hm hl he in
theorem parallel_full (hp : m.Parallel H) (hw : PreservesFiberForm g H)
    (hf : Linearization.RealChart.Flat (totalConnection P H θ r.conjugate r.smooth))
    (hg : PseudoFlat H θ) : ParallelOperators g H θ r.conjugate m :=
  ⟨r.relative ha hd,r.domain_of_full full hm,hl,hp,he,hw,hf,hg⟩

include ha hd full hm hl he in
theorem conjugate_full (hp : m.Parallel H) :
    (GeneratorAction.of_relative (r.relative ha hd) (r.domain_of_full full hm) hp he).Identity :=
  GeneratorAction.identity _ hl hp

end AdaptedCoordinates.RealFormData

namespace AdaptedCoordinates.RealFormData
variable [ConnectedSpace Y] (r : RealFormData P θ)
    (full : FullDomain g H m)
    (hm : r.HasHamiltonians g H)
    (hl : RelativeLaw g m) (he : Equivariant g m)
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (ho : SmoothTwo Ω) (hc : ClosedTwo Ω)

include full hm hl he ind ho hc in
/-- The two assertions of 4.13 for the full Hamiltonian algebra.
Relative holomorphy of the horizontal coefficients is needed only
to formulate the second assertion. -/
theorem prime_full :
    ∃! ζ : Subfibrations.TwoForm B S, SmoothTwo ζ ∧ BaseCorrection (P := P) H m Ω ζ ∧
      ∀ (u : SmoothSection B V P.f) {n : ℕ} (fr : S → Module.Basis (Fin n) ℂ B) (s : S),
        let e := fun t => fiberEquiv (verticalModel g (u.map t))
        let c := sectionComponents P u (RealConnection.quotientPartial P H)
          (RealConnection.quotientDbar P H) θ r.conjugate fr e
        let L := contraction (fr s) (sectionForm u (fun y => bilinear (Global.val Ω y)) s)
        let Z := contraction (fr s) (fun v w => Global.val ζ s ![v,w])
        (Frame.prime c s - Frame.doublePrime c s =
          L + (∑ i, let a := fr s i
              m.value (curvatureAxis H s a (Complex.I • a)) (u.map s) +
              4 * m.value (thetaCommutator θ r.conjugate s a) (u.map s)) - Z) ∧
        ∀ (ha : RelativeLift (RealConnection.quotientPartial P H))
          (hd : Lifting (RealConnection.quotientDbar P H)),
          Frame.prime c s - Frame.doublePrime c s =
            L + (∑ i, (r.relative ha hd).mixedMoment (r.domain_of_full full hm) he
              (full_curvature_in_domain P g H full.includes ind ho hc) (u.map s) (fr s i)) - Z := by
  have hcurv := full_curvature_in_domain P g H full.includes ind ho hc
  obtain ⟨ζ,⟨hs,hζ⟩,_⟩ := BaseCorrection.existsUnique ind ho hc hl hcurv
  refine ⟨ζ,⟨hs,hζ,?_⟩,fun η hη => hη.2.1.unique hζ⟩
  intro u n fr s
  have h := (r.domain_of_full full hm).prime r.smooth he u ind hζ _ _
    (RealConnection.inducesPartial P H) (RealConnection.inducesDbar P H) fr s
  refine ⟨h,fun ha hd => ?_⟩
  simp_rw [RelativePair.mixed_moment,u.right]
  exact h

end AdaptedCoordinates.RealFormData

end NonlinearBKNMorphism.Graphs.Hamiltonian
