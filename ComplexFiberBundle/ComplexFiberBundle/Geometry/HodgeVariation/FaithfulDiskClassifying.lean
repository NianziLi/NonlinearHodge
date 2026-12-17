import ComplexFiberBundle.Geometry.HodgeVariation.FaithfulDiskArray
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open BundleTypes

variable {P E S G ι κ η Z F : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι}
    {H : Charts G Z η} {e : η} {u : FixedTensor ι E Z}
    {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
    {j : CurveAtlas S κ} [IsTopologicalGroup G]

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

namespace Marked.FramedAtlas
variable (U : FramedAtlas A j H u) (pr : Principal A D H)

open FramedJet
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

variable
    [FiniteDimensional ℂ Z] (hc : ComplexSemisimple H e)

open TensorJet

variable [CompleteSpace F] [CompactSpace S] [T2Space P]
    (hu : fixedPair A H e F u) (hj : CurveCompatible j D)
    {m : ℕ} {Ω : Set (Fin m → ℂ)} {b : Fin m → ℂ}
    (R : Raw.Coordinates A Ω (ℂ × Z) Z)
open Exponential.UnitSection Exponential CompactJet MeasureTheory

/-- On the original smooth product (before the frame change), equality
of all the selected Hilbert components is equivalent to equality of the
two tensors for parameters in a common open neighborhood. -/
theorem SobolevVariation.faithful (hb : b ∈ Ω) (hs : U.SobolevVariation pr hc hu hj R b)
    (n : ℕ) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    let h := U.compatible pr hc hu hj
    let B := U.frameAtlas pr h
    let C := U.jetCoordinates pr h hc
    ∃ Y : Raw.Coordinates B Ω (ℂ × Z) Z,
      Raw.PrincipalLaw Y H e ∧
      (∀ t ∈ Ω, FrameAtlas.Carries A B (fixedTensorAt R.J R.Φ t) (fixedTensorAt Y.J Y.Φ t)) ∧
      UnitSection.Normal C Y.J Y.Φ b U.φ ∧
      ∃ (k : ℕ) (i : Fin k → κ) (W : Fin k → Set ℂ) (μ : ∀ a, Measure (W a)),
        (∀ a, CompactSpace (W a)) ∧ (∀ a, IsFiniteMeasure (μ a)) ∧
        (∀ a, Measure.IsOpenPosMeasure (μ a)) ∧ (∀ a, DiskArea (μ a)) ∧
        (∀ a, W a ⊆ (j.e (i a)).target) ∧
        (∀ x : S, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a)) ∧
        ∃ (y : Base m → FullArray Z μ n) (V : Set (Base m)), y b = 0 ∧ b ∈ V ∧
          IsOpen V ∧ V ⊆ Ω ∧
          (∀ t ∈ V, DifferentiableAt ℝ y t ∧
            FullRows i (y t) (fun k x => coord C Y.J Y.Φ b k (t,x))) ∧
          (∀ v, FullRows i (fderiv ℝ y b v)
            (fun k x => (C.readJ Y.J b v k x,readΦ C U.φ Y.J Y.Φ b v k x))) ∧
          (∀ v, ∃ X : fields B, X.val = orbitField Y.K b v ∧
            FullRows i (Complex.I • fderiv ℝ y b v - fderiv ℝ y b (Complex.I • v))
              (readValue C U.φ (orbitMap B Y.J Y.Φ b X))) ∧
          ∀ t ∈ V, ∀ s ∈ V, y t = y s ↔ ∀ k x, x ∈ (A.c k).target →
            R.J k (t,x) = R.J k (s,x) ∧ R.Φ k (t,x) = R.Φ k (s,x) := by
  let _ := hc.chartRing
  let _ := hc.chartAlgebra
  let h := U.compatible pr hc hu hj
  let B := U.frameAtlas pr h
  let C := U.jetCoordinates pr h hc
  obtain ⟨Y,hY,hcarries,hn,_⟩ := hs
  obtain ⟨hπ,_,hp,_,_,hsect,hf,_⟩ := U.canonical pr hc hu hj
  obtain ⟨ha,ha',hp',_⟩ := Raw.principalTensors Y hY hc hp
  have hproj : ∀ i z, z ∈ (j.e i).target →
      B.π ((B.c (C.idx i)).symm (axis H e z)) = (j.e i).symm z := by
    intro i z hz
    rw [hsect i z,hπ]
    exact (U.frame i _ hz).1.2.1
  obtain ⟨k,i,W,μ,hW,hμ,hpos,harea,hw,hcov,y,V,hy,hb',ho,hV,hr,hd,hj',he⟩ :=
    faithful_array C hp hc ha ha' hp' hb hn hf hproj n
  refine ⟨Y,hY,hcarries,hn,k,i,W,μ,hW,hμ,hpos,harea,hw,hcov,y,V,hy,hb',ho,hV,hr,hd,?_,?_⟩
  · exact fun v => ⟨⟨orbitField Y.K b v,induced ha hb v⟩,rfl,hj' v⟩
  · intro t ht s hs
    constructor
    · intro heq
      exact FrameAtlas.Carries.reflect h (hcarries t (hV ht)) (hcarries s (hV hs))
        (he t ht s hs heq)
    · intro hR
      have hy' : ∀ a x, x ∈ (B.c a).target →
          Y.J a (t,x) = Y.J a (s,x) ∧ Y.Φ a (t,x) = Y.Φ a (s,x) :=
        FrameAtlas.Carries.reflect (FrameAtlas.swapped (B := B) h)
          ((hcarries t (hV ht)).symm h) ((hcarries s (hV hs)).symm h) hR
      apply (hr t ht).2.congr (hr s hs).2
      intro a z hz
      filter_upwards [(j.e (i a)).open_target.eventually_mem (hw a hz)] with w hw'
      obtain ⟨h₁,h₂⟩ := hy' (C.idx (i a)) (axis H e w) (C.mem _ _ hw')
      simp only [coord,chartJ,chartForm,h₁,h₂]

end Marked.FramedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
