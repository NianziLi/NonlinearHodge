import ComplexFiberBundle.Geometry.HodgeVariation.MarkedSmoothCharts
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
open TensorJet Marked BundleTypes ProductChart Exponential Exponential.UnitSection CompactJet FramedJet
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P S E G ι α η κ : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B Z F : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι} {c : B → α → OpenPartialHomeomorph S ℂ}
    {H : Charts G Z η} {e : η}
    {D : Charts S (Fin 2 → ℝ) κ}
    {T : Parameter}

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [CompleteSpace F]
    [FiniteDimensional ℝ E] [T2Space S] [CompactSpace S] [SecondCountableTopology S]
    [T2Space G] [SecondCountableTopology G] [T2Space P] [SecondCountableTopology P]

variable [TopologicalSpace B] {U : Type*} [TopologicalSpace U]
    {Y : U → Type*} [∀ u, TopologicalSpace (Y u)]
    {M : ComplexBase U} {N : ComplexBase B} {φ : U → B}

open Marked.FamilyParam

section

variable {X : Type*} {r : Plots X} {n : ℕ}

/-- Read an ordinary smooth quotient coordinate in the chart of a
given finite-dimensional uniformizer. -/
theorem read_uniformizer (hr : ParamStable r) (C : GeometricChart r)
    (l : Coord C.D.dim →L[ℂ] ℂ) (σ : Coord n → X)
    {W : Set (Coord n)} (ho : IsOpen W) (hw : (0 : Coord n) ∈ W)
    (hσ : Saturated r (openParam W ho) (fun t => σ t.val))
    (hx : σ 0 ∈ range C.c) :
    ∃ u : Coord n → ℂ, DifferentiableAt ℂ u 0 ∧
      ∀ᶠ z in 𝓝 0, (C.coordinates (σ z)).map l = some (u z) := by
  let T := openParam W ho
  let v := fun t : T.Pts => σ t.val
  let U := v ⁻¹' range C.c
  have hu : IsOpen U := saturated_preimage_open C.open_range hσ
  let Q := paramPart T U hu
  have hq : IsOpen Q.region := ho.isOpenMap_subtype_val _ hu
  let p : Q.Pts := ⟨0,⟨0,hw⟩,hx,rfl⟩
  obtain ⟨a,ha,he⟩ := C.inverse_on_plot hr hσ
  obtain ⟨g,hg,eg⟩ := ha.2 p
  refine ⟨l ∘ g,l.differentiableAt.comp _ hg.self_of_nhds,?_⟩
  obtain ⟨V,hV,ho',hp⟩ := _root_.mem_nhds_iff.mp eg
  have hmem : (0 : Coord n) ∈ Subtype.val '' V := ⟨p,hp,rfl⟩
  filter_upwards [(hq.isOpenMap_subtype_val V ho').mem_nhds hmem] with z hz
  obtain ⟨y,hy,rfl⟩ := hz
  have hcy : C.c (a y) = σ y.val := he y
  rw [← hcy,C.coord_read]
  exact congrArg (fun z => some (l z)) (show g y.val = (a y).val from hV hy).symm

end

variable {h : Principal A D H} {hg : ComplexSemisimple H e}
    (slices : SliceAtlas (c := c) (F := F) h hg) (r : Plots (Joint F A c H e))

/-- At a smooth point the target admits ordinary quotient coordinates.
The finite-dimensional labels are the orbifold uniformizers. -/
def SliceAtlas.Presented : Prop :=
  letI := hg.chartRing
  letI := hg.chartAlgebra
  ParamStable r ∧
  (∀ y : SmoothPart (X := fun _ => S) (V := fun _ => P) F (fun _ => A) c H e,
    RegularPoint (Saturated r) (inclusion F (fun _ => A) c H e y)) ∧
  ∀ q u hu j₀ hj₀ l hl hj U w₀ hw₀,
    let p := (slices q u hu j₀ hj₀ l hl hj U w₀ hw₀).product
    ∃ (W : Set (Coord p.d)) (ho : IsOpen W), (0 : Coord p.d) ∈ W ∧
      Saturated r (openParam W ho) (fun t => p.label t.val)

omit [FiniteDimensional ℝ E] [T2Space S] [CompactSpace S] [SecondCountableTopology S]
    [T2Space G] [SecondCountableTopology G] [T2Space P] [SecondCountableTopology P]
    [TopologicalSpace B] in
theorem SliceAtlas.Presented.covered (hs : slices.Presented r) :
    slices.Covered r := by
  intro y
  obtain ⟨C,hy⟩ := (geometricChart_iff_regular hs.1 _).mpr (hs.2.1 y)
  refine ⟨C,hy,?_⟩
  intro L
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  intro q z hz u hu j₀ hj₀ l hl hj U w₀ hw₀
  let p := (slices q u hu j₀ hj₀ l hl hj U w₀ hw₀).product
  obtain ⟨W,ho,hw,hplot⟩ := hs.2.2 q u hu j₀ hj₀ l hl hj U w₀ hw₀
  have hx : q ∈ range C.c := by
    by_contra hn
    simp [GeometricChart.coordinates,hn] at hz
  exact read_uniformizer hs.1 C L p.label ho hw hplot (by rw [p.origin]; exact hx)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
end
