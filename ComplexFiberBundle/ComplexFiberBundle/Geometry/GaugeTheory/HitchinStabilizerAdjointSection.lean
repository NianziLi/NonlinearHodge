import ComplexFiberBundle.Geometry.GaugeTheory.HitchinStructureGroupTransport
import ComplexFiberBundle.Geometry.GaugeTheory.HitchinTransportRadialFrame
import ComplexFiberBundle.Geometry.GaugeTheory.HitchinStationaryGaugeSection

/-! # Adjoint sections for a fixed-frame family with a stabilizer group -/

noncomputable section

open Bundle CategoryTheory Set
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

universe u
variable {ι M A : Type u} [TopologicalSpace M] [PathConnectedSpace M]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]
  {E F W G S : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup S] [NormedSpace ℝ S]
  {cover : TransportCover ι M} {family : ℝ → MatrixConnectionAtlas E cover A}
  (V : M → Type*) [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,E)]

local notation "FG" => FundamentalGroupoid M

namespace MatrixConnectionAtlas.FixedFrameFamily

variable (data : FixedFrameFamily family) (R : SmoothUnitRepresentation A W) (w : W)

/-- The original adjoint-bundle charts and a fixed-frame connection
family give the transport input for global adjoint reconstruction.
The change-of-frame and Lie-fiber conditions follow from the group cocycle
and from the infinitesimal stabilizer. -/
def toAdjointTransportFrames (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)]
    (domain : ∀ i, cover.domain i = (e i).baseSet)
    (embed : F →L[ℝ] A) (injective : Function.Injective embed)
    (range_eq : range embed = (R.stabilizerLie w : Set A))
    (changeMem : ∀ i j x, x ∈ cover.domain i → x ∈ cover.domain j →
      (family 0).change i j x ∈ R.stabilizer w)
    (overlap : ∀ i j x, x ∈ (e i).baseSet ∩ (e j).baseSet → ∀ v,
      embed ((e i).coordChangeL ℝ (e j) x v) = frameConjugate ((family 0).change i j x) (embed v))
    (radial : ∀ i x, x ∈ (e i).baseSet → AdjointRadialFrameAt (E := E) (data.localTransport i) x) :
    AdjointTransportFrames (E := E) V data.transportVariation e where
  covers x := ⟨cover.indexAt x, domain _ ▸ cover.mem_domain x⟩
  frame := referenceChange (family := family)
  localTransport := data.localTransport
  transport_eq := fun _ {_ _} _ => rfl
  variation_eq := fun _ {_ _} _ => rfl
  embed := fun _ => embed
  injective := fun _ => injective
  coordChange i j x hx v := by
    have hi : x ∈ cover.domain i := (domain i).symm ▸ hx.1
    have hj : x ∈ cover.domain j := (domain j).symm ▸ hx.2
    let g := referenceChange (family := family) i (groupoidPoint x)
    let h := referenceChange (family := family) j (groupoidPoint x)
    have cocycle : (family 0).change i j x * g = h :=
      (family 0).change_comp (cover.indexAt x) i j x ⟨⟨cover.mem_domain x,hi⟩,hj⟩
    have frameEq : h * g⁻¹ = (family 0).change i j x := by rw [← cocycle]; group
    rw [overlap i j x hx v]
    exact congrArg (fun k => frameConjugate k (embed v)) frameEq.symm
  fiber := fun _ => (R.stabilizerLie w).toAddSubgroup
  range_mem i x hx a ha := by
    rw [range_eq]
    exact R.conjugate_mem_stabilizerLie
      (changeMem (cover.indexAt x) i x (cover.mem_domain x) ((domain i).symm ▸ hx)) ha
  radial := radial

/-- A stationary character tangent yields the actual adjoint section
for the global transport of a fixed-frame connection family. The
parameter derivative and preservation of Lie fibers are derived from
the stabilizer realization of the structure group. -/
theorem exists_covariant_section_of_stationary_character
    {e : ι → Trivialization F (π F V)} [∀ i, MemTrivializationAtlas (e i)]
    (frames : AdjointTransportFrames (E := E) V data.transportVariation e)
    (fiber_eq : ∀ x, frames.fiber x = (R.stabilizerLie w).toAddSubgroup)
    (lie : ∀ s i x, x ∈ ((family s).chart i).target → ∀ v,
      (family s).connection i x v ∈ R.stabilizerLie w)
    (changeMem : ∀ i j x, x ∈ cover.domain i → x ∈ cover.domain j →
      (family 0).change i j x ∈ R.stabilizer w)
    (b : FG) {m : ℕ} (loops : Fin m → End b) (generates : Subgroup.closure (range loops) = ⊤)
    (generator : G →L[ℝ] A) (inLie : ∀ q, generator q ∈ R.stabilizerLie w)
    (slice : S → Fin m → A) (T : S →L[ℝ] (Fin m → A)) (dSlice : HasFDerivAt slice T 0)
    (quotient : (Fin m → A) → S) (Q : (Fin m → A) →L[ℝ] S)
    (dQuotient : HasFDerivAt quotient Q (slice 0))
    (label : quotient ∘ generatorOrbitChart generator slice =ᶠ[nhds ((0,0) : G × S)] Prod.snd)
    (tangent : ∃ p : G × S, (((conjugationDerivative (slice 0)).comp generator).coprod T) p =
      (fun i => data.transportVariation.variation (loops i).asHom))
    (hTransport : ∀ i, (data.transportVariation.transport (loops i).asHom : A) = slice 0 i)
    (stationary : Q (fun i => data.transportVariation.variation (loops i).asHom) = 0) :
    ∃ s : ContMDiffSection 𝓘(ℝ,E) F ∞ V, frames.solvesCovariant V s := by
  let paths (x : FG) : b ⟶ x := ⟦PathConnectedSpace.somePath b.as x.as⟧
  apply frames.exists_covariant_section_of_stationary_character V b loops generates generator
    (fun q => fiber_eq b ▸ inLie q) slice T dSlice quotient Q dQuotient label _
    tangent hTransport (fun _ => rfl) stationary paths
  · intro x
    rw [fiber_eq x]
    exact data.rightTranslated_variation_mem R w lie changeMem (paths x)
  · intro x a ha
    rw [fiber_eq b] at ha
    rw [fiber_eq x]
    exact data.conjugate_transport_mem R w lie changeMem (paths x) ha

end MatrixConnectionAtlas.FixedFrameFamily
omit [FiniteDimensional ℝ A] in
/-- When the centralizer in the represented structure group is finite,
the global transport gauge is unique without a chosen base value. -/
theorem SmoothUnitRepresentation.gauge_eq_of_finite_stabilizerCentralizer
    (R : SmoothUnitRepresentation A W) (w : W)
    {X : Type*} [Groupoid X] (D : TransportVariation X A)
    (b : X) (paths : ∀ x : X, b ⟶ x)
    {κ : Type*} (loops : κ → End b)
    (finite : {u ∈ Units.val '' (R.stabilizer w : Set Aˣ) |
      ∀ i, Commute u (D.transport (loops i).asHom : A)}.Finite)
    {z₁ z₂ : X → A} (hb₁ : z₁ b ∈ R.stabilizerLie w) (hb₂ : z₂ b ∈ R.stabilizerLie w)
    (hz₁ : ∀ {x y : X} (f : x ⟶ y),
      D.variation f = z₁ y * (D.transport f : A) - (D.transport f : A) * z₁ x)
    (hz₂ : ∀ {x y : X} (f : x ⟶ y),
      D.variation f = z₂ y * (D.transport f : A) - (D.transport f : A) * z₂ x) :
    z₁ = z₂ := by
  apply D.gauge_eq_of_finite_centralizer b paths loops _ (R.stabilizerLie w).toAddSubgroup
    finite _ hb₁ hb₂ (@hz₁) (@hz₂)
  intro q hq
  exact Filter.Eventually.of_forall fun t =>
    R.exists_stabilizer_eq_exp ((R.stabilizerLie w).smul_mem t hq)

end NonlinearHodge.PaperGeometry.RelativeHolonomy
