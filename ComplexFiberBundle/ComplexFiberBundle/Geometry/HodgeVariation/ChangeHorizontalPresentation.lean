import ComplexFiberBundle.Geometry.HodgeVariation.HolomorphicAtlasIsomorphism

noncomputable section
open Filter Topology NonlinearHodge.PaperGeometry
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.ComplexGeometry.AssociatedBundle
open ComplexFiberBundle.Geometry.HarmonicMetrics
open ComplexFiberBundle.Geometry.HarmonicMetrics.Horizontal
open scoped Manifold ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X G : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [Group G] [TopologicalSpace G]
    {L : LieCharts G} {D : Type} [TopologicalSpace D] {Δ : Type*} [Group Δ] [MulAction Δ D]
    {π : D → X} {M N : Δ →* G} {τ : X → ℂ → D} {g : X → ℂ → G}
    {P : HolomorphicHiggsAtlas (chartAt ℂ : X → _) L}

abbrev SheetForm (L : LieCharts G) (X D : Type) :=
  X → (ℂ → D) → ℂ → ℂ →L[ℝ] Coord L.dim

def bCoeff (u : SheetForm L X D) (p : X) (t : ℂ → D) (w : ℂ) :=
  -coeff01 (u p t w 1) (u p t w (Complex.I • (1 : ℂ)))

def tCoeff (u : SheetForm L X D) (p : X) (t : ℂ → D) (w : ℂ) :=
  coeff10 (u p t w 1) (u p t w (Complex.I • (1 : ℂ)))

/-- All local data linking the holomorphic pair to a fixed horizontal
field. The choice of frame at the origin is deliberately free. -/
def Presents (P : HolomorphicHiggsAtlas (chartAt ℂ : X → _) L) (π : D → X)
    (M : Δ →* G) (u : SheetForm L X D) (τ : X → ℂ → D) (g : X → ℂ → G) : Prop :=
  FromSheets P π M τ g ∧
  ∀ p x, x ∈ P.U p →
    Siu.LiftGerm π p (chartAt ℂ p x) (τ p) ∧
    (∀ᶠ z in 𝓝 (chartAt ℂ p x), L.BarFrameAt (bCoeff u p (τ p)) (g p) z) ∧
    P.Φ p (chartAt ℂ p x) =
      L.frameAd (g p (chartAt ℂ p x))⁻¹ (tCoeff u p (τ p) (chartAt ℂ p x))

variable [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G]

theorem frameAd_mul (ss : SemisimpleGroup G) (a b : G) (v : Coord L.dim) :
    L.frameAd (a*b) v = L.frameAd a (L.frameAd b v) := by
  let Y := L.manifold
  let := L.charts
  have := L.countable
  let : NormedSpace ℝ Y.model := inferInstanceAs (NormedSpace ℝ (Coord L.dim))
  let : IsScalarTower ℝ ℂ Y.model := inferInstanceAs (IsScalarTower ℝ ℂ (Coord L.dim))
  obtain ⟨i,hG,_⟩ := L.groupStart ss
  let := i
  exact localAd_mul Y hG a b v

omit [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G] in
theorem frameAd_one (v : Coord L.dim) : L.frameAd 1 v = v := by
  have h : L.conjugationInChart 1 =ᶠ[𝓝 (L.coord 1 1)] id := by
    filter_upwards [(L.coord 1).open_target.mem_nhds ((L.coord 1).map_source (L.mem 1))] with w hw
    simp [LieCharts.conjugationInChart,(L.coord 1).right_inv hw]
  unfold LieCharts.frameAd
  rw [h.fderiv_eq,fderiv_id]
  rfl

/-- A constant intertwiner changes the horizontal presentation and
leaves the holomorphic Higgs pair unchanged. -/
theorem Presents.rebase (ss : SemisimpleGroup G) {u v : SheetForm L X D}
    (h : Presents P π M u τ g)
    (a : G) (ha : ∀ γ, N γ * a = a * M γ)
    (hv : ∀ p : X, ∀ z ∈ (chartAt ℂ p).target, ∀ t, Siu.LiftGerm π p z t →
      ∀ w, v p t z w = L.frameAd a (u p t z w)) :
    Presents P π N v τ (fun p z => a * g p z) := by
  refine ⟨⟨h.1.1,?_⟩,?_⟩
  · intro i j x hi hj
    obtain ⟨γ,hγ,he⟩ := h.1.2 i j x hi hj
    exact ⟨γ,hγ,by rw [he,mul_inv_rev,← mul_assoc (N γ),ha,mul_assoc,mul_assoc,inv_mul_cancel_left]⟩
  intro p x hx
  obtain ⟨ht,hg,he⟩ := h.2 p x hx
  have hm := (chartAt ℂ p).map_source (P.dom p hx)
  refine ⟨ht,?_,?_⟩
  · filter_upwards [hg,ht.eventually_nhds,(chartAt ℂ p).open_target.mem_nhds hm] with z hz htz hmz
    apply LieCharts.BarFrameAt.transport (φ := id) hz analyticAt_id a
    simp only [id_eq,deriv_id,map_one,one_smul,bCoeff,hv p z hmz (τ p) htz,
      coeff01,map_smul,map_add,map_neg]
  · rw [he,mul_inv_rev,frameAd_mul ss]
    have e : tCoeff v p (τ p) (chartAt ℂ p x) =
        L.frameAd a (tCoeff u p (τ p) (chartAt ℂ p x)) := by
      simp only [tCoeff,hv p _ hm (τ p) ht,coeff10,map_smul,map_sub]
    rw [e,← frameAd_mul ss a⁻¹ a,inv_mul_cancel,frameAd_one]

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
