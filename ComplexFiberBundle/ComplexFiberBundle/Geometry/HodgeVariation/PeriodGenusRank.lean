import ComplexFiberBundle.Geometry.HodgeVariation.CharacterRankOfSurface
import ComplexFiberBundle.Topology.Surfaces.OrientedEdgePresentation
import ComplexFiberBundle.Topology.Surfaces.PointedUniversalDeck

noncomputable section
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.HolomorphicConnections.FlatPrincipalDeckDescent
open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
namespace ComplexFiberBundle.Geometry.PeriodMaps.Automorphic
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {Y : Type} [TopologicalSpace Y] {g : ℕ}

/-- Real and imaginary parts split the additive periods of the fundamental group. -/
def periodParts (y : Y) :
    ↥(periodSpace (FundamentalGroup Y y)) ≃ₗ[ℝ] SurfaceCharacters y × SurfaceCharacters y where
  toFun f :=
    (AddMonoidHom.mk' (fun a => (f.val a.toMul).re) fun a b => by
      change (f.val (a.toMul * b.toMul)).re = _; rw [f.property]; rfl,
     AddMonoidHom.mk' (fun a => (f.val a.toMul).im) fun a b => by
      change (f.val (a.toMul * b.toMul)).im = _; rw [f.property]; rfl)
  invFun z := ⟨fun a => ⟨z.1 (Additive.ofMul a), z.2 (Additive.ofMul a)⟩,by
    intro a b
    exact Complex.ext (map_add z.1 (Additive.ofMul a) (Additive.ofMul b))
      (map_add z.2 (Additive.ofMul a) (Additive.ofMul b))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c f := by
    apply Prod.ext
    · apply AddMonoidHom.ext
      intro a
      exact Complex.smul_re c (f.val a.toMul)
    · apply AddMonoidHom.ext
      intro a
      exact Complex.smul_im c (f.val a.toMul)

/-- The prescribed basis of loop periods gives coordinates also for real group characters. -/
theorem realCoordinatesOfGenus (hg : HasGenus Y g) (y : Y) :
    Nonempty ((Fin (2*g) → ℝ) ≃ₗ[ℝ] SurfaceCharacters y) := by
  obtain ⟨v,hv,hu⟩ := hg.2 y
  let w : Fin (2*g) → ↥(realPeriodSpace y) := fun i => ⟨v i,hv i⟩
  let L : (Fin (2*g) → ℝ) →ₗ[ℝ] ↥(realPeriodSpace y) :=
    { toFun := fun c => ∑ i, c i • w i
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.smul_sum, smul_smul] }
  have hL (c : Fin (2*g) → ℝ) (p : Path y y) :
      (L c).val p = ∑ i, c i * v i p := by
    simp [L, w, Finset.sum_apply]
  have hb : Function.Bijective L := by
    constructor
    · intro a b e
      exact (hu _ (L a).property).unique (hL a) (fun p => by rw [e,hL])
    · intro χ
      obtain ⟨c,hc,_⟩ := hu _ χ.property
      exact ⟨c,Subtype.ext (funext fun p => (hL c p).trans (hc p).symm)⟩
  exact ⟨(LinearEquiv.ofBijective L hb).trans (periodCharacterEquiv y)⟩

/-- The real period convention in a family determines the handle count of the
oriented polygon through the complex period convention for its fundamental group. -/
theorem periodRankOfGenus (hg : HasGenus Y g) (y : Y) :
    Module.finrank ℂ (periodSpace (FundamentalGroup Y y)) = 2*g := by
  obtain ⟨e⟩ := realCoordinatesOfGenus hg y
  have h := (periodParts y).trans (e.symm.prodCongr e.symm)
  have he := Module.finrank_mul_finrank ℝ ℂ ↥(periodSpace (FundamentalGroup Y y))
  rw [Complex.finrank_real_complex,h.finrank_eq,Module.finrank_prod,Module.finrank_pi,
    Fintype.card_fin] at he
  omega

end ComplexFiberBundle.Geometry.PeriodMaps.Automorphic
