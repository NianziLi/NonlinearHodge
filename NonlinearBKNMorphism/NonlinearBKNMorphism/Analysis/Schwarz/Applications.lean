import NonlinearBKNMorphism.Analysis.Schwarz.FixedPoints
import NonlinearBKNMorphism.Analysis.Schwarz.Integrated
import NonlinearBKNMorphism.Analysis.ChernLu.LowerBound

/-!
# Applications of the local Chern–Lu calculation

These statements take the unitary chart data of Lemma 3.16. They derive
the C² regularity of the energy, the Chern–Lu identity and the required
inequality for the tensor product curvature.
-/

noncomputable section

open NonlinearHodge.PaperGeometry
open MeasureTheory
open scoped Manifold Topology

namespace NonlinearBKNMorphism.Schwarz

open ChernLu

variable {M E V ι : Type*} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 2 M]
  [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {B : M → Module.Basis ι ℂ E} {v : M → ι → V}

omit [IsManifold 𝓘(ℝ,E) 2 M] in
theorem kahlerChernLu (t : ∀ p, Frame B v p V) (T : M → KahlerTensor V)
    (hh : ∀ p, (t p).Holomorphic) (hflat : ∀ p, (t p).FlatChart)
    (hR : ∀ p x y, (t p).bisectional x y = -(T p).K x y) :
    ChernLu B v (fun p => (t p).grad) (fun p => (t p).base) (fun p x y => -(T p).K x y) := by
  intro p
  rw [Frame.chern_lu t hh hflat p]
  simp only [hR]

universe u

variable [FiniteDimensional ℂ V]

/-- Corollary 3.22 in unitary flat charts, with the cotangent bound
imposed on scalar covectors. Evaluation identifies equivariant holomorphic
sections with the common fixed points of the monodromy action. -/
def flatBundleFixedPoints
    (Γ : Type*) [Group Γ] (P Y : ComplexManifold.{u})
    [MulAction Γ P.carrier] [MulAction Γ Y.carrier] [PreconnectedSpace P.carrier]
    (x₀ : P.carrier) (π : P.carrier → M) (B : M → Module.Basis ι ℂ E) (hM : CompactSpace M)
    {μ κ : ℝ} (hm : 0 ≤ μ) (hk : 0 ≤ κ) (hpos : 0 < μ + κ)
    (h : ∀ f : EquivariantSection Γ P Y,
      ∃ (v : M → ι → V) (t : ∀ p, Frame B v p V) (T : M → KahlerTensor V),
        (∀ x : P.carrier, ∃ (C : Module.Basis ι ℂ P.model) (U : Y.model ≃ₗ[ℂ] V),
          ∀ i, U (mfderiv 𝓘(ℂ, P.model) 𝓘(ℂ, Y.model) f.val x (C i)) = v (π x) i) ∧
        (∀ p, (t p).Holomorphic) ∧ (∀ p, (t p).FlatChart) ∧
        (∀ p, ∃ K, (t p).CotangentMatrix K ∧ Frame.LowerBound K μ) ∧
        (∀ p x y, (t p).bisectional x y = -(T p).K x y) ∧
        (∀ p x, κ * ‖x‖ ^ 4 ≤ (T p).K x x)) :
    EquivariantSection Γ P Y ≃ MulAction.fixedPoints Γ Y.carrier := by
  apply fixedPointsOfCurvature (V := V) Γ P Y x₀ π B hM hm hk hpos
  intro f
  obtain ⟨v, t, T, hcol, hh, hflat, hb, hR, hf⟩ := h f
  refine ⟨v, T, _, _, hcol, Frame.energy_smooth t (fun p => (hh p).smooth),
    kahlerChernLu t T hh hflat hR, fun p => (t p).grad_nonneg, ?_, hf⟩
  intro p
  obtain ⟨K, hK, hl⟩ := hb p
  exact (t p).base_lower_bound (stdOrthonormalBasis ℂ V) hK hl

/-- Pullback of the fibre Kähler form by an actual real differential. -/
def realPullback (D : M → E →L[ℝ] V) (p : M) (x y : E) : ℝ :=
  (inner ℂ (D p x) (D p y)).im

variable [MeasurableSpace M] (ν : Measure M)

omit [FiniteDimensional ℂ V] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 2 M] in
/-- The sign change for the antiholomorphic case of Corollary 3.23.
The frame of the conjugate target may differ by an antiunitary map. -/
theorem anti_toledo {b : M → Module.Basis (Fin 1) ℂ E} {w : M → Fin 1 → V}
    (D : M → E →L[ℝ] V)
    (ha : ∀ p x, D p (Complex.I • x) = (-Complex.I) • D p x)
    (hw : ∀ p i, ‖D p (b p i)‖ = ‖w p i‖) :
    toledo ν b (realPullback D) = toledo ν b (-pulledForm b w) := by
  have hc (p : M) : Bochner.contraction (b p) (realPullback D p) =
      Bochner.contraction (b p) ((-pulledForm b w) p) := by
    change _ = Bochner.contraction (b p) (-(pulledForm b w p))
    have hn : Bochner.contraction (b p) (-(pulledForm b w p)) =
        -Bochner.contraction (b p) (pulledForm b w p) := by
      simp [Bochner.contraction]
    rw [hn, pulled_trace]
    simp [Bochner.contraction, realPullback, energy, ha, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hw, sq]
  unfold toledo Bochner.degree
  simp_rw [hc]

variable [OpensMeasurableSpace M] [CompactSpace M] [IsFiniteMeasure ν]

/-- Corollary 3.23 in flat charts. For the antiholomorphic conclusion,
D is the real vertical differential in the original target and w records
the holomorphic differential in the conjugate target. -/
theorem milnorWoodInFrames {b : M → Module.Basis (Fin 1) ℂ E} {w : M → Fin 1 → V}
    (t : ∀ p, Frame b w p V) (T : M → KahlerTensor V) {κ : ℝ} {g : ℕ}
    (hvol : ν.real Set.univ = 4 * Real.pi * (g - 1))
    (hh : ∀ p, (t p).Holomorphic) (hflat : ∀ p, (t p).FlatChart)
    (hb : ∀ p, ∃ K, (t p).CotangentMatrix K ∧ Frame.LowerBound K (-1))
    (hR : ∀ p x y, (t p).bisectional x y = -(T p).K x y)
    (hk : 0 < κ) (hf : ∀ p x, κ * ‖x‖ ^ 4 ≤ (T p).K x x) :
    (0 ≤ toledo ν b (pulledForm b w) ∧ toledo ν b (pulledForm b w) ≤ (g - 1) / κ) ∧
    ∀ D : M → E →L[ℝ] V, (∀ p x, D p (Complex.I • x) = (-Complex.I) • D p x) →
      (∀ p i, ‖D p (b p i)‖ = ‖w p i‖) →
      -((g - 1) / κ) ≤ toledo ν b (realPullback D) ∧ toledo ν b (realPullback D) ≤ 0 := by
  have hbase (p : M) : -energy w p ≤ (t p).base := by
    obtain ⟨K, hK, hl⟩ := hb p
    simpa using (t p).base_lower_bound (stdOrthonormalBasis ℂ V) hK hl
  have h := sectionalMilnorWood ν b w T hvol (Frame.energy_smooth t (fun p => (hh p).smooth))
    (kahlerChernLu t T hh hflat hR) (fun p => (t p).grad_nonneg) hbase hk hf
  refine ⟨h.1, fun D ha hw => ?_⟩
  rw [anti_toledo ν D ha hw]
  exact h.2

end NonlinearBKNMorphism.Schwarz
