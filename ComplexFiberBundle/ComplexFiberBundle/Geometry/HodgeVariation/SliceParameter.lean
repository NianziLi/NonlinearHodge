import ComplexFiberBundle.Geometry.HodgeVariation.BlockFamily
import ComplexFiberBundle.Geometry.HodgeVariation.ExponentialParameterDerivative
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedModelTransport
import ComplexFiberBundle.Geometry.HodgeVariation.BlockMarkedProjection

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {G E P S ι κ η Z F : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace P] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]


variable {A : Atlas P E S G ι} {u : Coord n → FixedTensor ι E Z}
    {σ : ℂ × Coord n → P} {x : ℂ × Coord n}
    {H : Charts G Z η} {e : η}


open FamilyParam Exponential
open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedAtlas
open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover.Embeddings
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

/-- Holomorphic exponential parameters at a fixed principal point.
The coordinates are endomorphisms and forms on the real tangent model. -/
def InExponential (U : Set (Coord n)) (i : ι) (p : E)
    (u : Coord n → FixedTensor ι E Z) : Prop :=
  let J := (u 0).J i p
  let φ := (u 0).Φ i p
  ∃ (M : Coord n → E →L[ℝ] E) (ψ : Coord n → E →L[ℝ] Z),
    (∀ r, J (J r) = -r) ∧
    ∀ t ∈ U, (u t).J i p = expJ J (M t) ∧
      (u t).Φ i p = expForm J (M t) φ (ψ t) ∧
      IsUnit (plus J (M t)) ∧
      DifferentiableAt ℝ M t ∧ DifferentiableAt ℝ ψ t ∧
      (∀ r, M t (J r) = -J (M t r)) ∧
      (∀ r, (φ + ψ t) (J r) = Complex.I • (φ + ψ t) r) ∧
      (∀ v r, fderiv ℝ M t (Complex.I • v) r = J (fderiv ℝ M t v r)) ∧
      ∀ v r, fderiv ℝ ψ t (Complex.I • v) r = Complex.I • fderiv ℝ ψ t v r

variable {U V : Set (Coord n)} {c : Coord n → κ → OpenPartialHomeomorph S ℂ}

theorem InExponential.cr [CompleteSpace E] {i : ι} {p : E}
    (h : InExponential U i p u) (ho : IsOpen U) {t : Coord n} (ht : t ∈ U) :
    (∀ v w, fderiv ℝ (fun s => (u s).J i p) t (Complex.I • v) w =
      (u t).J i p (fderiv ℝ (fun s => (u s).J i p) t v w)) ∧
    (∀ v w, fderiv ℝ (fun s => (u s).Φ i p) t (Complex.I • v) w =
      Complex.I • fderiv ℝ (fun s => (u s).Φ i p) t v w) := by
  obtain ⟨M,ψ,hJ,hr⟩ := h
  obtain ⟨h₁,_,hi,hd,hp,_,hf,hm,hψ⟩ := hr t ht
  have hh := (ho.eventually_mem ht).mono hr
  have eq₁ : (fun s => (u s).J i p) =ᶠ[𝓝 t] fun s => expJ ((u 0).J i p) (M s) :=
    hh.mono fun s hs => hs.1
  have eq₂ : (fun s => (u s).Φ i p) =ᶠ[𝓝 t] fun s =>
      expForm ((u 0).J i p) (M s) ((u 0).Φ i p) (ψ s) :=
    hh.mono fun s hs => hs.2.1
  rw [eq₁.fderiv_eq,eq₂.fderiv_eq,h₁]
  exact parameter_derivatives hJ hi hd hp (hh.mono fun s hs => hs.2.2.2.2.2.1) hf hm hψ

open scoped Manifold

variable [IsTopologicalGroup G] [FiniteDimensional ℝ E] [Nonempty P]
    [ChartedSpace ℂ S] [T2Space S] [CompactSpace S]
    {Y Q R ν : Type*} [TopologicalSpace Y] [TopologicalSpace Q]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    {B : Y → Atlas Q R S G ν} {N : ComplexBase Y}
    {c₀ : Y → κ → OpenPartialHomeomorph S ℂ}
    {g : ℕ}

/-- The exponential image, written in the fixed product before changing
the marking. No choice of holomorphic parameter-dependent gauge occurs. -/
structure TensorMap (A : Atlas P E S G ι) (V : Set (Coord n))
    (u : Coord n → FixedTensor ι E Z) : Prop where
  op : IsOpen V
  smooth : ∀ i t, t ∈ V → ∀ p ∈ (A.c i).target,
    ContDiffAt ℝ ∞ (fun q : Coord n × E => (u q.1).J i q.2) (t,p) ∧
    ContDiffAt ℝ ∞ (fun q : Coord n × E => (u q.1).Φ i q.2) (t,p)
  exp : ∀ i, ∀ p ∈ (A.c i).target, InExponential V i p u

omit [T2Space S] [CompactSpace S] in
theorem TensorMap.realize (s : TensorMap A V u)
    (a : ComplexAtlas S) (pr : Principal A (surfaceAtlas a) H)
    (hg : ComplexSemisimple H e) (ho : IsOpen U) (hs : U ⊆ V)
    (hu : ∀ t ∈ U, stablePair A (c t) H e F (u t))
    (hc : let _ := smoothCharts S
          ∀ k t, t ∈ U → ∀ x, x ∈ (c t k).source →
            (∀ᶠ y : Coord n × S in 𝓝 (t,x), y.2 ∈ (c y.1 k).source) ∧
            ContMDiffAt ((𝓘(ℝ,Coord n)).prod 𝓘(ℝ,SurfaceMarking.Plane)) 𝓘(ℝ,ℂ) ∞
              (fun y => c y.1 k y.2) (t,x) ∧
            DifferentiableAt ℂ (fun y => c y k x) t)
    (hm : Compatible U c) :
    ∃ fr : Frames (openParam U ho) (fun _ => P) κ Z,
      familyIn (fun _ => A) (fun t => c t.val) H (fun t => u t.val) fr := by
  exact block_family pr hg ho hu
    (fun i t ht p hp => (s.smooth i t (hs ht) p hp).1)
    (fun i t ht p hp => ((s.exp i p hp).cr s.op (hs ht)).1)
    (fun i t ht p hp => (s.smooth i t (hs ht) p hp).2.differentiableAt (by simp))
    (fun i t ht p hp => ((s.exp i p hp).cr s.op (hs ht)).2)
    (marked_projection a pr hc) hm

open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] [Nonempty P] in
theorem labeled_family (ho : IsOpen U)
    (hc : RelativeCoordinates N c₀) (hg : HasGenus S g) (h2 : 2 ≤ g)
    {w : Coord n → Space F B c₀ H e}
    (hr : ∃ fr : Frames (openParam U ho) (fun _ => P) κ Z,
      familyIn (fun _ => A) (fun t => c t.val) H (fun t => u t.val) fr)
    (hp : N.plots (openParam U ho) (fun t => (w t.val).1))
    (hm : letI := smoothCharts S
          ∃ (o : SurfaceOrientation S) (α : Coord n → DirectDiffeo o),
          ∀ t ∈ U, isotopyClass o (α t) = isotopyClass o (MarkedMaps.unitMark o) ∧
            c t = markedCurveCharts (surfaceHomeo (α t)) (c₀ (w t).1) ∧
            CTWLabel o (c t) A (u t) (w t).2.val) :
    families F B c₀ H e N (openParam U ho) (fun t => w t.val) := by
  let _ := smoothCharts S
  obtain ⟨o,α,hα⟩ := hm
  obtain ⟨fr,hfr⟩ := hr
  exact families_of_ctwLabels (α := fun t => α t.val) hc hg h2
    (fun t => (hα _ t.property).1) (fun t => (hα _ t.property).2.1)
    hp hfr (fun t => (hα _ t.property).2.2)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block
end
