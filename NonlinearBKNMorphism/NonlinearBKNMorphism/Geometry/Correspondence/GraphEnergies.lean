import NonlinearBKNMorphism.Geometry.Correspondence.BundleContinuity

/-!
# Continuity and integration of the normal energies of a graph

The pointwise identifications of the vertical product with Hermitian
spaces need no regularity. Pairings of the graph coefficients are recovered
from the two fiber metrics, and their projections from the graph metric.
The trace is taken in an arbitrary pointwise unitary frame.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs

noncomputable section

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}

open MeasureTheory Coupling Transgression

open LocalMetric

variable {I : TotalJ P} {K : TotalJ Q} {θ : HiggsTensor P} {η : HiggsTensor Q}
    {H : Horizontal P} {G : Horizontal Q} {metric : GraphMetric P Q I}
    {ω₁ : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ}
    {ω₂ : (z : Z) → RealT B W z →ₗ[ℝ] RealT B W z →ₗ[ℝ] ℝ}

namespace GraphChart

variable {F : SmoothMorphism P Q} {E : X → Type*} {n : ℕ}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    (C : GraphChart F I E n) (h : C.IsUnitaryFor metric)
    (g : ContinuousForm (B × V) (fun y => (metric.source y).realPart))

local notation "TX" => TangentBundle 𝓘(ℝ,B × V) X
local notation "TZ" => TangentBundle 𝓘(ℝ,B × W) Z

variable (r : ContinuousData I θ H ω₁) (s : ContinuousData K η G ω₂)
    (res : ∀ x (a b : verticalSpace B V P.f x),
      ω₁ x a.val b.val = ((metric.first x).form a b).im)
    (res' : ∀ z (a b : verticalSpace B W Q.f z),
      ω₂ z a.val b.val = ((metric.second z).form a b).im)

/-- Coefficients obtained in a unitary chart from continuous vertical pairs.
This definition uses only the topology on the two tangent bundles. -/
inductive Generated (x : X) : ((y : X) → E y) → Prop
  | pair {u : (y : X) → verticalSpace B V P.f y}
      {v : (y : X) → verticalSpace B W Q.f (F.map y)}
      (hu : ContinuousAt (fun y => (⟨y,(u y).val⟩ : TX)) x)
      (hv : ContinuousAt (fun y => (⟨F.map y,(v y).val⟩ : TZ)) x) :
      Generated x (fun y => C.identify y (u y,v y))
  | add {u v} : Generated x u → Generated x v → Generated x (fun y => u y + v y)
  | sub {u v} : Generated x u → Generated x v → Generated x (fun y => u y - v y)
  | smul (c : ℂ) {u} : Generated x u → Generated x (fun y => c • u y)

include h r s res res' in
theorem inner_continuous {x} {u v} (hu : C.Generated x u) (hv : C.Generated x v) :
    ContinuousAt (fun y => inner ℂ (u y) (v y)) x := by
  induction hu with
  | @pair a b ha hb =>
    induction hv with
    | @pair c d hc hd =>
      simp only [h.isometric]
      exact (r.hermitian res (p := id) (a := a) (b := c) ha hc).add
        (s.hermitian res' (p := F.map) (a := b) (b := d) hb hd)
    | add _ _ i j => simp only [inner_add_right]; exact i.add j
    | sub _ _ i j => simp only [inner_sub_right]; exact i.sub j
    | smul _ _ i => simp only [inner_smul_right]; exact continuousAt_const.mul i
  | add _ _ i j => simp only [inner_add_left]; exact i.add j
  | sub _ _ i j => simp only [inner_sub_left]; exact i.sub j
  | smul _ _ i => simp only [inner_smul_left]; exact continuousAt_const.mul i

private theorem continuous_derivative {x : X} {a : (y : X) → RealT B V y}
    (ha : ContinuousAt (fun y => (⟨y,a y⟩ : TX)) x) (F : SmoothMorphism P Q) :
    ContinuousAt (fun y => (⟨F.map y,F.d y (a y)⟩ : TZ)) x :=
  (F.smooth.continuous_tangentMap (by simp)).continuousAt.comp ha

include r s in
theorem generated_differential {x : X} {a : (y : X) → RealT B V y}
    (ha : ContinuousAt (fun y => (⟨y,a y⟩ : TX)) x) :
    C.Generated x (fun y => C.differentialMap H G y (a y)) := by
  have he (y : X) : F.graphDu H G y (a y) =
      (H.verticalMap y (a y), G.verticalMap (F.map y) (F.d y (a y))) := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      rw [Horizontal.verticalMap_apply, F.d_over]
      rfl
  change C.Generated x (fun y => C.identify y (F.graphDu H G y (a y)))
  simp only [he]
  exact .pair (r.vertical.continuousAt.comp ha)
    (s.vertical.continuousAt.comp (continuous_derivative ha F))

include r s in
theorem generated_t {x : X} {a : (y : X) → RealT B V y}
    (ha : ContinuousAt (fun y => (⟨y,a y⟩ : TX)) x) :
    C.Generated x (fun y => C.tMap θ η y (a y)) := by
  have e := Generated.pair (C := C) (x := x)
    (u := fun y => θ.theta y (bundleD (B := B) (V := V) P.f y (a y)))
    (v := fun y => η.theta (F.map y)
      (bundleD (B := B) (V := W) Q.f (F.map y) (F.d y (a y))))
    (r.field.continuousAt.comp ha) (s.field.continuousAt.comp (continuous_derivative ha F))
  simp only [F.d_over] at e
  exact e

include r s in
theorem generated_q {x : X} {a : (y : X) → RealT B V y}
    (ha : ContinuousAt (fun y => (⟨y,a y⟩ : TX)) x) :
    C.Generated x (fun y => C.qMap K y (a y)) := by
  have hu := continuous_derivative ha F
  have hv : ContinuousAt (fun y =>
      (⟨F.map y,K.J (F.map y) (F.d y (I.J y (a y)))⟩ : TZ)) x :=
    s.complex.continuousAt.comp (continuous_derivative
      (a := fun y => I.J y (a y)) (r.complex.continuousAt.comp ha) F)
  refine .pair (u := fun _ => 0) (v := fun y => F.dbar I K y (a y)) ?_ ?_
  · change ContinuousAt (fun y => (⟨id y, (0 : RealT B V y)⟩ : TX)) x
    rw [Bochner.continuousAt_tangent_iff continuousAt_id]
    simp only [map_zero]
    exact continuousAt_const
  · change ContinuousAt (fun y => (⟨F.map y, (2 : ℝ)⁻¹ •
      (F.d y (a y) + K.J (F.map y) (F.d y (I.J y (a y))))⟩ : TZ)) x
    rw [Bochner.continuousAt_tangent_iff F.smooth.continuous.continuousAt] at hu hv ⊢
    simp only [map_add, map_smul]
    exact (continuousAt_const (y := (2 : ℝ)⁻¹)).smul (hu.add hv)

/-- The maps contributing to a single normal energy have a common
rotation law and are generated by continuous vertical pairs. -/
structure RegularCoefficient (L : (y : X) → RealT B V y →ₗ[ℝ] E y) (k : ℂ) : Prop where
  gen : ∀ (x : X) (a : (y : X) → RealT B V y),
    ContinuousAt (fun y => (⟨y,a y⟩ : TX)) x → C.Generated x (fun y => L y (a y))
  rotate : ∀ y v, L y (I.J y v) = k • L y v

variable {L M : (y : X) → RealT B V y →ₗ[ℝ] E y} {k : ℂ}

theorem RegularCoefficient.add {C : GraphChart F I E n}
    (u : C.RegularCoefficient L k) (v : C.RegularCoefficient M k) :
    C.RegularCoefficient (fun y => L y + M y) k where
  gen x a ha := (u.gen x a ha).add (v.gen x a ha)
  rotate y w := by simp only [LinearMap.add_apply, u.rotate, v.rotate, smul_add]

theorem RegularCoefficient.sub {C : GraphChart F I E n}
    (u : C.RegularCoefficient L k) (v : C.RegularCoefficient M k) :
    C.RegularCoefficient (fun y => L y - M y) k where
  gen x a ha := (u.gen x a ha).sub (v.gen x a ha)
  rotate y w := by simp only [LinearMap.sub_apply, u.rotate, v.rotate, smul_sub]

include h r s res res' in
theorem continuousTests_of_regular (u : C.RegularCoefficient L k) : C.ContinuousTests H L := by
  intro x a b ha hb
  have hw : ContinuousAt (fun y => (⟨y,(H.verticalMap y (a y)).val⟩ : TX)) x :=
    r.vertical.continuousAt.comp ha
  exact C.inner_continuous h r s res res'
    (.pair (u := fun y => H.verticalMap y (a y))
      (v := fun y => F.dv y (H.verticalMap y (a y))) hw (continuous_derivative hw F))
    (u.gen x b hb)

variable [∀ x, (C.tangent x).HasOrthogonalProjection]

include h g r s res res' in
/-- Continuity of the squared Hilbert–Schmidt norm after orthogonal projection
onto the normal space. -/
theorem continuous_normalTrace (u : C.RegularCoefficient L k) (hk : ‖k‖ = 1) :
    Continuous (fun y => ∑ i, ‖(C.tangent y)ᗮ.starProjection (L y (C.frame y i))‖ ^ 2) := by
  let A := fun y => (realDot _).compl₁₂ (L y) (L y) - C.projectionForm y (L y)
  have eq (y : X) (v : RealT B V y) : A y v v =
      ‖(C.tangent y)ᗮ.starProjection (L y v)‖ ^ 2 := by
    change realDot _ (L y v) (L y v) - C.projectionForm y (L y) v v = _
    let _ := InnerProductSpace.rclikeToReal ℂ (E y)
    rw [projectionForm_diag, show realDot _ (L y v) (L y v) = ‖L y v‖ ^ 2 from
      real_inner_self_eq_norm_sq (L y v)]
    linarith only [(C.tangent y).norm_sq_eq_add_norm_sq_starProjection (L y v)]
  have t := C.continuousTests_of_regular h r s res res' u
  have d := C.continuous_diagonal h g A
    (fun y v => by rw [eq, eq, u.rotate, map_smul, norm_smul, hk, one_mul])
    (fun x a b ha hb => (Complex.continuous_re.continuousAt.comp
      (C.inner_continuous h r s res res' (u.gen x a ha) (u.gen x b hb))).sub
      (C.continuous_mixed h g r s res res' t t ha hb))
  simp only [eq] at d
  exact d

/-- Regularity of the densities entering both integral identities of Theorem 6.10. -/
structure RegularEnergies (K : TotalJ Q) (θ : HiggsTensor P) (η : HiggsTensor Q)
    (H : Horizontal P) (G : Horizontal Q) : Prop where
  conjugate : Continuous (Frame.conjugate (C.operators K θ η H G))
  energy : Continuous (Frame.energy (C.operators K θ η H G))
  anomaly : Continuous (Frame.anomaly (C.coeff K θ η H G) C.tangent)
  prime : Continuous (Frame.prime (C.operators K θ η H G))
  doublePrime : Continuous (Frame.doublePrime (C.operators K θ η H G))

include h g r s res res' in
theorem regularEnergies_of_continuous : C.RegularEnergies K θ η H G := by
  have hp : C.RegularCoefficient (C.pMap θ η H G) Complex.I := by
    refine ⟨?_, C.pMap_rotate θ η H G⟩
    intro x a ha
    have u := C.generated_differential r s ha
    have v := C.generated_differential r s (a := fun y => I.J y (a y))
      (r.complex.continuousAt.comp ha)
    exact (Generated.smul (2 : ℂ)⁻¹ (u.sub (.smul Complex.I v))).add (C.generated_t r s ha)
  have hq : C.RegularCoefficient (C.qMap K) (-Complex.I) :=
    ⟨fun _ _ ha => C.generated_q r s ha, fun y v => by rw [qMap_rotate, neg_smul]⟩
  have ht : C.RegularCoefficient (C.tMap θ η) Complex.I :=
    ⟨fun _ _ ha => C.generated_t r s ha, C.tMap_rotate θ η⟩
  have hb : C.RegularCoefficient (C.bMap K H G) (-Complex.I) := by
    refine ⟨?_, fun y v => by rw [bMap_rotate, neg_smul]⟩
    intro x a ha
    have u := C.generated_differential r s ha
    have v := C.generated_differential r s (a := fun y => I.J y (a y))
      (r.complex.continuousAt.comp ha)
    exact (hq.gen x a ha).sub (.smul (2 : ℂ)⁻¹ (u.add (.smul Complex.I v)))
  have hi := Complex.norm_I
  have hj : ‖-Complex.I‖ = 1 := (norm_neg _).trans hi
  refine ⟨?_, ?_, C.continuous_anomaly h g r s res res', ?_, ?_⟩
  · have u := C.continuous_normalTrace h g r s res res' (hp.add ht) hi
    have v := C.continuous_normalTrace h g r s res res' (hq.add hb) hj
    refine (u.add v).congr fun x => ?_
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [LinearMap.add_apply, map_add]
    rfl
  · have u := C.continuous_normalTrace h g r s res res' (hp.sub ht) hi
    have v := C.continuous_normalTrace h g r s res res' (hq.sub hb) hj
    refine (u.add v).congr fun x => ?_
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [LinearMap.sub_apply, map_sub]
    rfl
  · have u := C.continuous_normalTrace h g r s res res' hp hi
    have v := C.continuous_normalTrace h g r s res res' hb hj
    refine (u.add v).congr fun x => ?_
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    rfl
  · have u := C.continuous_normalTrace h g r s res res' ht hi
    have v := C.continuous_normalTrace h g r s res res' hq hj
    refine (v.add u).congr fun x => ?_
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    rfl

variable {N : X → Type*} [∀ x, LieRing (N x)] [∀ x, LieAlgebra ℂ (N x)]
    [∀ x, Module ℝ (N x)]

/-- On compatible coefficient data the same regularity holds for the divergence.
This uses the pointwise identity and needs no integration by parts. -/
theorem RegularEnergies.divergence {C : GraphChart F I E n}
    [∀ x, (C.tangent x).HasOrthogonalProjection]
    (R : C.RegularEnergies K θ η H G) {d : (x : X) → Fin n → Direction (E x) (N x)}
    (hc : Frame.Compatible (C.coeff K θ η H G) d) :
    Continuous (Frame.divergence (C.coeff K θ η H G) d) := by
  refine (((R.energy.sub R.conjugate).sub R.anomaly).div_const 2).congr fun x => ?_
  simp only [Pi.sub_apply, operators]
  linarith only [Frame.harmonic_anomaly (C.coeff K θ η H G) C.tangent d hc x]

variable [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]

theorem RegularEnergies.integrable {C : GraphChart F I E n}
    [∀ x, (C.tangent x).HasOrthogonalProjection]
    (R : C.RegularEnergies K θ η H G) (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    Integrable (Frame.conjugate (C.operators K θ η H G)) μ ∧
    Integrable (Frame.energy (C.operators K θ η H G)) μ ∧
    Integrable (Frame.anomaly (C.coeff K θ η H G) C.tangent) μ ∧
    Integrable (Frame.prime (C.operators K θ η H G)) μ ∧
    Integrable (Frame.doublePrime (C.operators K θ η H G)) μ :=
  ⟨R.conjugate.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    R.energy.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    R.anomaly.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    R.prime.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    R.doublePrime.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩

variable (K : TotalJ Q) (θ : HiggsTensor P) (η : HiggsTensor Q)
    (H : Horizontal P) (G : Horizontal Q)
    (d : (x : X) → Fin n → Direction (E x) (N x))
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    [FiniteDimensional ℝ B]

/-- Theorem 6.10(ii) from a localized divergence. Only the contracted
derivative is required in a volume chart. -/
theorem morphism_anomaly_localized (hf : F.FiberwiseHolomorphic)
    (hc : Frame.Compatible (C.coeff K θ η H G) d) (R : C.RegularEnergies K θ η H G)
    [MeasurableSpace (B × V)] [BorelSpace (B × V)] (da : Measure (B × V))
    [Measure.IsAddHaarMeasure da]
    (D : Bochner.LocalizedDifferential μ da (Frame.divergence (C.coeff K θ η H G) d)) :
    ((∫ x, Frame.conjugate (C.operators K θ η H G) x ∂μ) -
      (∫ x, Frame.energy (C.operators K θ η H G) x ∂μ) = -C.phi K θ η H G μ) ∧
    (F.IsHiggs I K θ η → C.phi K θ η H G μ = 0) ∧
    (F.IsFlat H G → (F.IsHiggs I K θ η ↔ C.phi K θ η H G μ = 0)) := by
  rw [C.flat_iff K θ η H G hf, C.higgs_iff K θ η H G hf]
  exact Frame.compact_anomaly _ C.tangent d μ hc R.conjugate R.energy R.anomaly
    (R.divergence hc) (Bochner.localized_stokes μ da D).2

end GraphChart

open NzLean.DifferentialGeometry.Definition216
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open Sections SmoothMorphism

variable (H : RealConnection B V P.f) (G : RealConnection B W Q.f)
    (g₁ : FiberwiseKahlerMetric P) (g₂ : FiberwiseKahlerMetric Q)
    (h : (x : X) → Hermitian _ ((inducedJ P H).J x))

variable (θ : AlmostHiggsField P) (η : AlmostHiggsField Q)
    (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (ηbar : (z : Z) → antiSpace B →ₗ[ℂ] Q.T10 z)
    (hθ : SmoothConjugateField P θbar) (hη : SmoothConjugateField Q ηbar)

local notation "I₁" => inducedJ P H
local notation "I₂" => inducedJ Q G
local notation "T₁" => realHiggs P θ
local notation "T₂" => realHiggs Q η
local notation "D₁" => shiftedHorizontal P H θ θbar hθ
local notation "D₂" => shiftedHorizontal Q G η ηbar hη
local notation "m₀" => bundleMetric H g₁ g₂ h

/-- On the original bundles with smooth connection and Higgs data, the
canonical vertical two-forms suffice for continuity of all five densities.
No closed extension or flatness equation is used here. -/
theorem bundle_regularEnergies
    (cs : ContinuousForm (B × V) (fun x => (h x).fundamentalForm))
    (f : SmoothMorphism P Q) (hf : f.FiberwiseHolomorphic) :
    (f.unitaryChart m₀ hf).RegularEnergies I₂ T₁ T₂ D₁ D₂ := by
  have r := bundle_continuousData P H θ θbar hθ (Ω := Bochner.connectionForm g₁ H)
    (Bochner.continuous_connectionForm g₁ H)
  have s := bundle_continuousData Q G η ηbar hη (Ω := Bochner.connectionForm g₂ G)
    (Bochner.continuous_connectionForm g₂ G)
  apply (f.unitaryChart m₀ hf).regularEnergies_of_continuous
    (f.unitaryChart_isUnitaryFor m₀ hf) (continuous_sourceMetric H h cs) r s
  · intro x a b
    exact ((Bochner.connectionForm_induces g₁ H).restricts x a b).trans
      (fiberHermitian_im P g₁ x a b).symm
  · intro x a b
    exact ((Bochner.connectionForm_induces g₂ G).restricts x a b).trans
      (fiberHermitian_im Q g₂ x a b).symm

end
end NonlinearBKNMorphism.Graphs
