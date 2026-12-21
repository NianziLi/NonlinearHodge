import NonlinearBKNMorphism.Examples.Projective537Gram

/-!
# §5.37 – unitary affine charts on a projective space

The homogeneous coordinate ratio descends through the quotient by nonzero
scalars. Unitary charts with an arbitrary choice of first axis cover the
whole projective space, including the case of a one-dimensional ambient space.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subbundles.Projective537.Affine

open scoped LinearAlgebra.Projectivization ContDiff

variable {k : ℕ} {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  (e : Ambient k ≃ₗᵢ[ℂ] G)

/-- The distinguished homogeneous coordinate in a unitary frame. -/
def index (w : G) : ℂ := (e.symm w).ofLp.1

/-- Affine coordinates obtained by normalizing the distinguished coordinate. -/
def ratioCoord (w : G) : Model k := (index e w)⁻¹ • (e.symm w).ofLp.2

private theorem components_smooth :
    ContDiff ℂ ∞ (fun w => (e.symm w).ofLp) :=
  ((WithLp.linearEquiv 2 ℂ (ℂ × Model k)).toContinuousLinearMap.comp
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap).contDiff

theorem index_smooth : ContDiff ℂ ∞ (index e) := (components_smooth e).fst

theorem ratio_smooth (w : G) (hw : index e w ≠ 0) : ContDiffAt ℂ ∞ (ratioCoord e) w :=
  ((index_smooth e).contDiffAt.inv hw).smul (components_smooth e).snd.contDiffAt

theorem ratio_lift (w : G) (hw : index e w ≠ 0) :
    e (representative (ratioCoord e w)) = (index e w)⁻¹ • w := by
  apply e.symm.injective
  rw [e.symm_apply_apply, map_smul]
  apply WithLp.ofLp_injective 2
  change ((1 : ℂ), ratioCoord e w) =
    ((index e w)⁻¹ * index e w, (index e w)⁻¹ • (e.symm w).ofLp.2)
  rw [inv_mul_cancel₀ hw]
  rfl

private theorem index_smul (a : ℂ) (w : G) : index e (a • w) = a * index e w := by
  unfold index
  rw [map_smul]
  rfl

private def domain : Set (ℙ ℂ G) :=
  {p | Projectivization.lift (K := ℂ) (fun w : {v : G // v ≠ 0} => index e w ≠ 0) (by
    intro w v a h
    have ha : a ≠ 0 := fun h₀ => w.property (by rw [h, h₀, zero_smul])
    rw [h, index_smul]
    simp [ha]) p}

private def coordinates : ℙ ℂ G → Model k :=
  Projectivization.lift (K := ℂ) (fun w : {v : G // v ≠ 0} => ratioCoord e w) (by
    intro w v a h
    have ha : a ≠ 0 := fun h₀ => w.property (by rw [h, h₀, zero_smul])
    rw [h, ratioCoord, index_smul, map_smul]
    change (a * index e v)⁻¹ • (a • (e.symm v).ofLp.2) = _
    rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ ha, mul_one]
    rfl)

private theorem domain_open : IsOpen (domain e) := by
  rw [← (Projectivization.isQuotientMap_mk' (K := ℂ)).isOpen_preimage]
  exact isOpen_ne_fun ((index_smooth e).continuous.comp continuous_subtype_val) continuous_const

private theorem continuous_coordinates (p : ℙ ℂ G) (hp : p ∈ domain e) :
    ContinuousAt (coordinates e) p := by
  let v : {w : G // w ≠ 0} := ⟨p.rep, p.rep_ne_zero⟩
  have he : Projectivization.mk' ℂ v = p := Projectivization.mk_rep _
  rw [← he] at hp ⊢
  apply Projectivization.isOpenQuotientMap_mk'.continuousAt_comp_iff.mp
  exact (ratio_smooth e v hp).continuousAt.comp continuous_subtype_val.continuousAt

private theorem index_one (z : Model k) : index e (e (representative z)) = 1 := by
  rw [index, e.symm_apply_apply]
  rfl

/-- The chart opposite the hyperplane with distinguished coordinate zero. -/
def affineChart : OpenPartialHomeomorph (ℙ ℂ G) (Model k) where
  source := domain e
  target := Set.univ
  toFun := coordinates e
  invFun := point e
  map_source' _ _ := Set.mem_univ _
  map_target' z _ := by
    change index e (e (representative z)) ≠ 0
    rw [index_one]
    exact one_ne_zero
  left_inv' := by
    intro p
    induction p using Projectivization.ind with
    | h w hw =>
      intro h
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      exact ⟨(index e w)⁻¹, (ratio_lift e w h).symm⟩
  right_inv' z _ := by
    change ratioCoord e (e (representative z)) = z
    rw [ratioCoord, index_one, e.symm_apply_apply, inv_one, one_smul]
    rfl
  open_source := domain_open e
  open_target := isOpen_univ
  continuousOn_toFun := fun p hp => (continuous_coordinates e p hp).continuousWithinAt
  continuousOn_invFun := (continuous_point e).continuousOn

theorem chart_source (w : G) (hw : w ≠ 0) :
    Projectivization.mk ℂ w hw ∈ (affineChart e).source ↔ index e w ≠ 0 := Iff.rfl

theorem chart_read (w : G) (hw : w ≠ 0) :
    affineChart e (Projectivization.mk ℂ w hw) = ratioCoord e w := rfl

theorem chart_target : (affineChart e).target = Set.univ := rfl

theorem chart_inverse (z : Model k) : (affineChart e).symm z = point e z := rfl

variable [FiniteDimensional ℂ G]

private theorem basis_with_first (h : Module.finrank ℂ G = k+1) (w : G) (hw : ‖w‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (k+1)) ℂ G, b 0 = w := by
  let s : Set (Fin (k+1)) := {0}
  have hv : Orthonormal ℂ (s.domRestrict (fun _ => w)) := by
    refine ⟨fun _ => hw, ?_⟩
    intro i j hij
    have hi : i.val = 0 := i.property
    have hj : j.val = 0 := j.property
    exact (hij (Subtype.ext (hi.trans hj.symm))).elim
  obtain ⟨b,hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (h.trans (Fintype.card_fin _).symm)
  exact ⟨b, hb 0 rfl⟩

/-- Every point is the origin of a unitary affine chart. -/
theorem chart_center (h : Module.finrank ℂ G = k+1) (p : ℙ ℂ G) :
    ∃ e : Ambient k ≃ₗᵢ[ℂ] G, point e 0 = p := by
  have hv : ‖representative (0 : Model k)‖ = 1 := by
    have hsq := norm_representative (0 : Model k)
    simp [scale] at hsq
    exact hsq.resolve_right (by linarith [norm_nonneg (representative (0 : Model k))])
  let a : ℂ := (‖p.rep‖ : ℂ)⁻¹
  have hw : ‖a • p.rep‖ = 1 := by
    rw [norm_smul, show a = (‖p.rep‖ : ℂ)⁻¹ from rfl, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr p.rep_ne_zero)]
  obtain ⟨b,hb⟩ := basis_with_first (ambient_finrank k) _ hv
  obtain ⟨c,hc⟩ := basis_with_first h _ hw
  let d := b.equiv c (Equiv.refl _)
  refine ⟨d, Eq.trans ?_ (Projectivization.mk_rep p)⟩
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨a, ?_⟩
  rw [← hb, ← hc]
  exact (b.equiv_apply_basis c (Equiv.refl _) 0).symm

theorem chart_cover (h : Module.finrank ℂ G = k+1) (p : ℙ ℂ G) :
    ∃ e : Ambient k ≃ₗᵢ[ℂ] G, p ∈ (affineChart e).source := by
  obtain ⟨d, rfl⟩ := chart_center h p
  exact ⟨d, (affineChart d).map_target (show (0 : Model k) ∈ (affineChart d).target from trivial)⟩

end NonlinearBKNMorphism.Subbundles.Projective537.Affine
