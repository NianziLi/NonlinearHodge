import ComplexFiberBundle.Geometry.GaugeTheory.HitchinGaugeManifold

/-! # Global adjoint reconstruction from relative monodromy -/

noncomputable section

open Bundle Set Filter CategoryTheory
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

section Conjugation

variable {A : Type*} [Ring A]

/-- The matrix representative under a change of frame. -/
def frameConjugate (g : Aˣ) (u : A) : A :=
  (g : A) * u * (↑g⁻¹ : A)

theorem frameConjugate_change (g h : Aˣ) (u : A) :
    frameConjugate (h * g⁻¹) (frameConjugate g u) = frameConjugate h u := by
  have ik : (↑g⁻¹ : A) * (g : A) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  dsimp [frameConjugate]
  rw [mul_inv_rev]
  simp only [inv_inv, Units.val_mul]
  calc
    _ = (h : A) * ((↑g⁻¹ : A) * g) * u * ((↑g⁻¹ : A) * g) * (↑h⁻¹ : A) := by noncomm_ring
    _ = _ := by rw [ik,mul_one,mul_one]

@[simp] theorem frameConjugate_neg (g : Aˣ) (u : A) :
    frameConjugate g (-u) = -frameConjugate g u := by
  simp [frameConjugate]

end Conjugation

section Reconstruction

variable {M E F A : Type*} [TopologicalSpace M] [PathConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]
  (V : M → Type*) [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,E)]

local notation "FG" => FundamentalGroupoid M
def groupoidPoint (x : M) : FundamentalGroupoid M := (FundamentalGroupoid.equiv M).symm x

/-- The locally framed connection and its variation, with their
radial transport description in the real coordinates at x. -/
structure AdjointRadialFrameAt (D : TransportVariation FG A) (x : M) where
  domain : Set E
  openDomain : IsOpen domain
  center : chartAt E x x ∈ domain
  connection : C(E,E →L[ℝ] A)
  variation : C(E,E →L[ℝ] A)
  connection_smooth : ContDiffOn ℝ ∞ connection domain
  variation_smooth : ContDiffOn ℝ ∞ variation domain
  paths : ∀ y ∈ domain, ∀ᶠ v in 𝓝 (0 : E),
    ∃ P : groupoidPoint ((chartAt E x).symm y) ⟶ groupoidPoint ((chartAt E x).symm (y + v)),
      ↑(D.transport P) = radialTransport connection y v ∧
      D.variation P = radialTransportVariation connection variation y v

/-- Local frames for an adjoint bundle, together with the comparison of
geometric parallel transport and its variation with their radial
coordinate models. The reference frame is only a pointwise choice. -/
structure AdjointTransportFrames {ι : Type*} (D : TransportVariation FG A)
    (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)] where
  covers : ∀ x : M, ∃ i, x ∈ (e i).baseSet
  frame : ι → FG → Aˣ
  localTransport : ι → TransportVariation FG A
  transport_eq : ∀ i {x y : FG} (P : x ⟶ y),
    (localTransport i).transport P = frame i y * D.transport P * (frame i x)⁻¹
  variation_eq : ∀ i {x y : FG} (P : x ⟶ y),
    (localTransport i).variation P = (frame i y : A) * D.variation P * (↑(frame i x)⁻¹ : A)
  embed : ι → F →L[ℝ] A
  injective : ∀ i, Function.Injective (embed i)
  coordChange : ∀ i j x, x ∈ (e i).baseSet ∩ (e j).baseSet → ∀ y,
    embed j ((e i).coordChangeL ℝ (e j) x y) =
      frameConjugate (frame j (groupoidPoint x) * (frame i (groupoidPoint x))⁻¹) (embed i y)
  fiber : FG → AddSubgroup A
  range_mem : ∀ i x, x ∈ (e i).baseSet → ∀ {w : A}, w ∈ fiber (groupoidPoint x) →
    frameConjugate (frame i (groupoidPoint x)) w ∈ range (embed i)
  radial : ∀ i x, x ∈ (e i).baseSet → AdjointRadialFrameAt (E := E) (localTransport i) x

/-- The global section satisfies the covariant variation equation in
each of the chosen local frames. -/
def AdjointTransportFrames.solvesCovariant
    {ι : Type*} {D : TransportVariation FG A} {e : ι → Trivialization F (π F V)}
    [∀ i, MemTrivializationAtlas (e i)]
    (data : AdjointTransportFrames (E := E) V D e) (s : ContMDiffSection 𝓘(ℝ,E) F ∞ V) : Prop :=
  ∀ i x (hx : x ∈ (e i).baseSet) (w : E),
    let r := data.radial i x hx
    let c := chartAt E x x
    let localValue : E → A := fun y =>
      let p := (chartAt E x).symm y
      data.embed i (e i (TotalSpace.mk' F p (s p))).2
    r.variation c w = fderiv ℝ localValue c w +
      r.connection c w * localValue c - localValue c * r.connection c w

/-- From generating-loop commutators to a unique global adjoint section
for the fixed infinitesimal base value. The section uses the negative
of the groupoid frame gauge, as required by the convention d+A. -/
theorem AdjointTransportFrames.exists_section_of_fundamentalGenerators
    {ι : Type*} {D : TransportVariation FG A} {e : ι → Trivialization F (π F V)}
    [∀ i, MemTrivializationAtlas (e i)]
    (data : AdjointTransportFrames (E := E) V D e)
    (b : FG) (q : A) (base : q ∈ data.fiber b)
    (generators : Set (End b)) (generates : Subgroup.closure generators = ⊤)
    (loop : ∀ ℓ ∈ generators, D.variation ℓ.asHom = q * (D.transport ℓ.asHom : A) - (D.transport ℓ.asHom : A) * q)
    (paths : ∀ x : FG, b ⟶ x)
    (rightTranslated : ∀ x,
      D.variation (paths x) * (↑(D.transport (paths x))⁻¹ : A) ∈ data.fiber x)
    (preserve : ∀ x ⦃w : A⦄, w ∈ data.fiber b →
      (D.transport (paths x) : A) * w * (↑(D.transport (paths x))⁻¹ : A) ∈ data.fiber x) :
    ∃ z : FG → A, (z b = q ∧ ∀ {x y : FG} (P : x ⟶ y),
      D.variation P = z y * (D.transport P : A) - (D.transport P : A) * z x) ∧
      ∃! s : ContMDiffSection 𝓘(ℝ,E) F ∞ V,
        (∀ i x, x ∈ (e i).baseSet →
          data.embed i (e i (TotalSpace.mk' F x (s x))).2 =
            -(frameConjugate (data.frame i (groupoidPoint x)) (z (groupoidPoint x)))) ∧
        data.solvesCovariant V s := by
  obtain ⟨z,hz,_⟩ := (D.existsUnique_gauge_iff_fundamentalGenerators b q generators generates).mp loop
  have fiber_mem := gauge_mem_adjoint_fiber D b data.fiber z (hz.1.symm ▸ base) hz.2 paths rightTranslated preserve
  let gauge (i : ι) (x : FG) := frameConjugate (data.frame i x) (z x)
  let value (i : ι) (x : M) := -(gauge i (groupoidPoint x))
  have gaugeLaw (i : ι) {x y : FG} (P : x ⟶ y) :
      (data.localTransport i).variation P =
        gauge i y * ((data.localTransport i).transport P : A) -
          ((data.localTransport i).transport P : A) * gauge i x :=
    gaugeLaw_changeFrame D (data.localTransport i) (data.frame i) (data.transport_eq i)
      (data.variation_eq i) z hz.2 P
  have smooth (i : ι) : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,A) ∞ (value i) (e i).baseSet := by
    intro x hx
    let r := data.radial i x hx
    exact (contMDiffAt_groupoidGauge_of_radialChart (data.localTransport i) (gauge i)
      (gaugeLaw i) x r.domain r.openDomain r.center r.connection r.variation
      r.connection_smooth r.variation_smooth r.paths).contMDiffWithinAt
  have rangeCondition (i : ι) (x : M) (hx : x ∈ (e i).baseSet) : value i x ∈ range (data.embed i) := by
    rw [show value i x = frameConjugate (data.frame i (groupoidPoint x)) (-(z (groupoidPoint x))) from
      (frameConjugate_neg _ _).symm]
    exact data.range_mem i x hx ((data.fiber (groupoidPoint x)).neg_mem (fiber_mem (groupoidPoint x)))
  have conjugates (i j : ι) (x : M) (_ : x ∈ (e i).baseSet ∩ (e j).baseSet) :
      value j x = frameConjugate (data.frame j (groupoidPoint x) * (data.frame i (groupoidPoint x))⁻¹) (value i x) := by
    change -(frameConjugate (data.frame j (groupoidPoint x)) (z (groupoidPoint x))) =
      frameConjugate (data.frame j (groupoidPoint x) * (data.frame i (groupoidPoint x))⁻¹)
        (-(frameConjugate (data.frame i (groupoidPoint x)) (z (groupoidPoint x))))
    rw [frameConjugate_neg,frameConjugate_change]
  obtain ⟨s,hs,unique⟩ := existsUnique_adjointSection_of_matrix_frames 𝓘(ℝ,E) V e data.covers
    data.embed data.injective (fun i j x => data.frame j (groupoidPoint x) * (data.frame i (groupoidPoint x))⁻¹)
    data.coordChange value rangeCondition smooth conjugates
  refine ⟨z,hz,s,⟨hs,?_⟩,fun t ht => unique t ht.1⟩
  intro i x hx w
  let r := data.radial i x hx
  let c := chartAt E x x
  let p : E → M := (chartAt E x).symm
  let zCoord : E → A := fun y => gauge i (groupoidPoint (p y))
  let sCoord : E → A := fun y => data.embed i (e i (TotalSpace.mk' F (p y) (s (p y)))).2
  have dz : HasFDerivAt zCoord (gaugeDerivative (r.connection c) (r.variation c) (zCoord c)) c :=
    hasFDerivAt_gauge_of_radialPaths (data.localTransport i) (groupoidPoint ∘ p)
      (gauge i) (gaugeLaw i) r.connection r.variation c (r.paths c r.center)
  have chartSource : x ∈ (chartAt E x).source := mem_chart_source E x
  have pc : p c = x := (chartAt E x).left_inv chartSource
  have hp : ContinuousAt p c := (chartAt E x).symm.continuousAt ((chartAt E x).map_source chartSource)
  have nearFrame : ∀ᶠ y in 𝓝 c, p y ∈ (e i).baseSet :=
    hp (pc.symm ▸ (e i).open_baseSet.mem_nhds hx)
  have eq : sCoord =ᶠ[𝓝 c] fun y => -(zCoord y) :=
    nearFrame.mono fun y hy => hs i (p y) hy
  have ds := dz.neg.congr_of_eventuallyEq eq
  change r.variation c w = fderiv ℝ sCoord c w +
    r.connection c w * sCoord c - sCoord c * r.connection c w
  rw [ds.fderiv, eq.self_of_nhds]
  simp only [ContinuousLinearMap.neg_apply, gaugeDerivative_apply, mul_neg, neg_mul, sub_eq_add_neg]
  abel

end Reconstruction

end NonlinearHodge.PaperGeometry.RelativeHolonomy
