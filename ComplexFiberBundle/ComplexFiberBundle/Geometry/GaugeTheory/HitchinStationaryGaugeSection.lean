import ComplexFiberBundle.Geometry.GaugeTheory.HitchinGlobalAdjointGauge
import ComplexFiberBundle.Geometry.Hitchin.TraceCoordinates.HitchinCharacterTangent

/-! # Stationary character tangents give global adjoint sections -/

noncomputable section

open Bundle Set Filter CategoryTheory
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {M E F A G S : Type*} [TopologicalSpace M] [PathConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup S] [NormedSpace ℝ S]
  (V : M → Type*) [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,E)]

local notation "FG" => FundamentalGroupoid M

/-- A vanishing character-coordinate derivative yields a smooth
section of the adjoint bundle solving δA = D_A ζ in its frames.
The proof uses the same generating loops for the character coordinates,
the pointwise fundamental-groupoid gauge, and its geometric recovery. -/
theorem AdjointTransportFrames.exists_covariant_section_of_stationary_character
    {ι : Type*} {D : TransportVariation FG A} {e : ι → Trivialization F (π F V)}
    [∀ i, MemTrivializationAtlas (e i)]
    (data : AdjointTransportFrames (E := E) V D e)
    (b : FG) {m : ℕ} (loops : Fin m → End b) (generates : Subgroup.closure (range loops) = ⊤)
    (generator : G →L[ℝ] A) (inFiber : ∀ q, generator q ∈ data.fiber b)
    (slice : S → Fin m → A) (T : S →L[ℝ] (Fin m → A)) (dSlice : HasFDerivAt slice T 0)
    (quotient : (Fin m → A) → S) (Q : (Fin m → A) →L[ℝ] S)
    (dQuotient : HasFDerivAt quotient Q (slice 0))
    (label : quotient ∘ generatorOrbitChart generator slice =ᶠ[𝓝 ((0,0) : G × S)] Prod.snd)
    (v : Fin m → A)
    (tangent : ∃ p : G × S, (((conjugationDerivative (slice 0)).comp generator).coprod T) p = v)
    (hTransport : ∀ i, (D.transport (loops i).asHom : A) = slice 0 i)
    (hVariation : ∀ i, D.variation (loops i).asHom = v i)
    (stationary : Q v = 0)
    (paths : ∀ x : FG, b ⟶ x)
    (rightTranslated : ∀ x,
      D.variation (paths x) * (↑(D.transport (paths x))⁻¹ : A) ∈ data.fiber x)
    (preserve : ∀ x ⦃w : A⦄, w ∈ data.fiber b →
      (D.transport (paths x) : A) * w * (↑(D.transport (paths x))⁻¹ : A) ∈ data.fiber x) :
    ∃ s : ContMDiffSection 𝓘(ℝ,E) F ∞ V, data.solvesCovariant V s := by
  obtain ⟨q,hq⟩ := (quotientDerivative_eq_zero_iff_conjugation generator slice T dSlice
    quotient Q dQuotient label v tangent).mp stationary
  have onGenerators : ∀ ℓ ∈ range loops,
      D.variation ℓ.asHom = generator q * (D.transport ℓ.asHom : A) - (D.transport ℓ.asHom : A) * generator q := by
    rintro _ ⟨i,rfl⟩
    rw [hTransport,hVariation]
    exact congrFun hq i
  obtain ⟨_,_,s,hs,_⟩ :=
    data.exists_section_of_fundamentalGenerators V b (generator q) (inFiber q) (range loops)
      generates onGenerators paths rightTranslated preserve
  exact ⟨s,hs.2⟩

section FiniteCentralizer

variable {X B : Type*} [Groupoid X] [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- If a matrix Lie algebra element commutes with the given matrices and
its exponential near the identity belongs to their finite centralizer,
then the Lie algebra element is zero. -/
theorem eq_zero_of_finite_matrix_centralizer {ι : Type*} (ρ : ι → B)
    (carrier : Set B) (finite : {u ∈ carrier | ∀ i, Commute u (ρ i)}.Finite)
    {q : B} (commutes : ∀ i, Commute q (ρ i))
    (exp_mem : ∀ᶠ t : ℝ in 𝓝 0, NormedSpace.exp (t • q) ∈ carrier) :
    q = 0 := by
  let e : ℝ → B := fun t => NormedSpace.exp (t • q)
  have he : HasDerivAt e q 0 := by
    have h := (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := B)).comp_hasDerivAt_of_eq 0
      ((hasDerivAt_id (0 : ℝ)).smul_const q) (by simp)
    simpa only [e, Function.comp_def, id_eq, ContinuousLinearMap.one_apply, one_smul] using h
  let away : Set B := {u ∈ carrier | ∀ i, Commute u (ρ i)} \ {1}
  have closed : IsClosed away := (finite.subset (diff_subset : away ⊆ _)).isClosed
  have near : ∀ᶠ t : ℝ in 𝓝 0, e t ∈ awayᶜ :=
    he.continuousAt.preimage_mem_nhds (closed.isOpen_compl.mem_nhds (by simp [away,e]))
  have constant : e =ᶠ[𝓝 0] fun _ => 1 := by
    filter_upwards [near, exp_mem] with t ht hm
    by_contra hne
    exact ht ⟨⟨hm, fun i => ((commutes i).smul_left t).exp_left⟩, hne⟩
  exact (he.congr_of_eventuallyEq constant.symm).unique (hasDerivAt_const (0 : ℝ) (1 : B))

/-- Finiteness of the represented centralizer removes the base-value
normalization from uniqueness of a fundamental-groupoid gauge. -/
theorem TransportVariation.gauge_eq_of_finite_centralizer
    (D : TransportVariation X B) (b : X) (paths : ∀ x : X, b ⟶ x)
    {ι : Type*} (loops : ι → End b) (carrier : Set B) (fiber : AddSubgroup B)
    (finite : {u ∈ carrier | ∀ i, Commute u (D.transport (loops i).asHom : B)}.Finite)
    (exp_mem : ∀ q ∈ fiber, ∀ᶠ t : ℝ in 𝓝 0, NormedSpace.exp (t • q) ∈ carrier)
    {z₁ z₂ : X → B} (hb₁ : z₁ b ∈ fiber) (hb₂ : z₂ b ∈ fiber)
    (hz₁ : ∀ {x y : X} (f : x ⟶ y),
      D.variation f = z₁ y * (D.transport f : B) - (D.transport f : B) * z₁ x)
    (hz₂ : ∀ {x y : X} (f : x ⟶ y),
      D.variation f = z₂ y * (D.transport f : B) - (D.transport f : B) * z₂ x) :
    z₁ = z₂ := by
  have commutes (i : ι) : Commute (z₁ b - z₂ b) (D.transport (loops i).asHom : B) := by
    let r : B := D.transport (loops i).asHom
    change (z₁ b - z₂ b) * r = r * (z₁ b - z₂ b)
    apply sub_eq_zero.mp
    calc
      _ = (z₁ b * r - r * z₁ b) - (z₂ b * r - r * z₂ b) := by noncomm_ring
      _ = 0 := by rw [← hz₁ (loops i).asHom, ← hz₂ (loops i).asHom, sub_self]
  have base : z₁ b = z₂ b := sub_eq_zero.mp
    (eq_zero_of_finite_matrix_centralizer _ carrier finite commutes
      (exp_mem _ (fiber.sub_mem hb₁ hb₂)))
  obtain ⟨z, _, unique⟩ :=
    (D.existsUnique_gauge_iff_loop_commutator b (z₁ b) paths).mp (fun f => hz₁ f)
  exact (unique z₁ ⟨rfl, @hz₁⟩).trans (unique z₂ ⟨base.symm, @hz₂⟩).symm

end FiniteCentralizer

end NonlinearHodge.PaperGeometry.RelativeHolonomy
