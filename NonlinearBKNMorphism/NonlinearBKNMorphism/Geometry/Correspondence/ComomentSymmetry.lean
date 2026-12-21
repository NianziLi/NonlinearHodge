import NonlinearBKNMorphism.Geometry.Correspondence.FiberSymmetry
import NonlinearBKNMorphism.Geometry.Correspondence.ComomentGeometry

/-!
# Symplecticity from the vertical comoment equation

The equation on the real generators makes every pulled-back
contraction exact. Parallelism and equivariance are unnecessary.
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
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 2000000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}

local notation "IB" => 𝓘(ℝ,B)

open NzLean.RelativelyKahlerFibrations.Definition42
open Coupling Coupling.Global Graphs.Hamiltonian Graphs.Hamiltonian.AdaptedCoordinates
open Graphs.Hamiltonian.GeometricData Graphs.SmoothMorphism
open Bochner VectorField

local instance comomentSymmetryBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
local instance comomentSymmetryDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

variable {g : FiberwiseKahlerMetric P} {θ : AlmostHiggsField P}
    {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x} {m : FiberComoment B E P.f}
    {H : RealConnection B E P.f}

include H in
theorem symplectic_of_comoment (hb : SmoothConjugateField P θbar)
    (hd : FiberDomain θ θbar m) (hl : RelativeLaw g m) :
    SymplecticGenerators g θ θbar := by
  intro s b p z α h
  let a := axisCoord s b
  let R := realGenerator θ θbar s a
  have ha : m.Admissible R s := hd.admissible H hb _ _
  let μ := m.value R ∘ p
  have hm : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 2 μ y ∧
      ∀ w, α w y = -fderiv ℝ μ y w := by
    filter_upwards [h] with y hy
    obtain ⟨hp,hf,hv⟩ := hy
    have hx : P.f (p y) ∈ (chartAt B s).source := by rw [hf]; exact mem_chart_source _ _
    obtain ⟨hR,hφ⟩ := hl s R ha (p y) hx
    refine ⟨(contMDiffAt_iff_contDiffAt.mp (hR.comp y hp)).of_le (by simp),?_⟩
    intro w
    obtain ⟨V,hV,e⟩ := hv w
    have d := mfderiv_comp y (hR.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at d
    have ed : fderiv ℝ μ y w = Global.D (B × E) ℝ (m.value R) (p y) V.val :=
      (DFunLike.congr_fun d w).trans (congrArg _ hV.symm)
    have eq : verticalField m ha (p y) hx =
        realRepresentative (p y) (Graphs.Hamiltonian.intrinsic θ θbar (p y) b) := by
      have eq' : verticalField m ha (p y) hx =
          Graphs.realVertical P (p y) (Graphs.Hamiltonian.intrinsic θ θbar (p y) b) := by
        apply Subtype.ext
        change (Graphs.realVertical P (p y) (Graphs.Hamiltonian.intrinsic θ θbar (p y)
          (baseAxis s a (P.f (p y))))).val = _
        rw [hf,show baseAxis s a s = b from center_axis s b]
      rw [eq']
      apply Subtype.ext
      exact congrArg (fun q : P.T10 (p y) => vr q.val)
        (graph10_representative (p y) _).symm
    rw [ed,hφ,neg_neg,eq]
    exact e
  have d := hm.self_of_nhds.1
  have hμ : DifferentiableAt ℝ (fderiv ℝ μ) z :=
    (d.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h' (v w : E) : fderiv ℝ (α v) z w = -fderiv ℝ (fderiv ℝ μ) z w v := by
    have he : α v =ᶠ[𝓝 z] -(fun y => fderiv ℝ μ y v) :=
      hm.mono fun _ hy => hy.2 v
    rw [he.fderiv_eq,fderiv_neg,fderiv_clm_apply hμ (differentiableAt_const v)]
    simp
  intro v w
  rw [h',h',(d.isSymmSndFDerivAt (by simp)).eq w v]

theorem symplectic_of_geometry {Ω : Subfibrations.TwoForm (B × E) X}
    (d : ComomentGeometry g H θ θbar m Ω) : SymplecticGenerators g θ θbar :=
  symplectic_of_comoment (H := H) d.conjugate d.domain d.vertical

end NonlinearBKNMorphism.HarmonicMetric
