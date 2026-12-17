import ComplexFiberBundle.Geometry.PeriodMaps.PeriodQuotientReconstruction
import ComplexFiberBundle.Algebra.LieGroups.HolomorphicQuotientAtlas

/-! # The rank-one Dolbeault quotient in a marked holomorphic period family -/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "R" => (Fin k → ℝ)
local notation "Z" => (Fin k → ℂ)
local notation "I" => (Fin k → ℤ)
local notation "W" => E × (Z × Z)
variable (π : E → MarkedPeriodMatrix k) (X : E → FamilyEnd k) (Y : E → (FamilyEnd k)ˣ)

/-- The quotient map from holomorphic cotangent coordinates, using the
same underlying period-lattice quotient as the de Rham model. -/
def dolbeaultQuotientMap (w : W) : Quotient (Setoid.ker (familyPeriodUnits X Y)) :=
  Quotient.mk _ (w.1,complexCotangentEquiv.symm w.2)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem dolbeaultQuotientMap_surjective :
    Function.Surjective (dolbeaultQuotientMap X Y) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ z =>
    obtain ⟨b,v⟩ := z
    refine ⟨(b,complexCotangentEquiv v),?_⟩
    change Quotient.mk _ (b,complexCotangentEquiv.symm (complexCotangentEquiv v)) = Quotient.mk _ (b,v)
    rw [LinearEquiv.symm_apply_apply]

theorem dolbeaultQuotientMap_localHomeomorph (hx : Continuous X) (hy : Continuous Y) :
    IsLocalHomeomorph (dolbeaultQuotientMap X Y) :=
  (markedQuotient_localHomeomorph X Y hx hy).comp
    ((Homeomorph.refl E).prodCongr
      (complexCotangentEquiv (k := k)).toContinuousLinearEquiv.symm.toHomeomorph).isLocalHomeomorph

/-- Lattice translation in the holomorphic cotangent chart. -/
def dolbeaultTranslation (m n : I) (w : W) : W :=
  (w.1,(w.2.1 + (fun i => (m i : ℂ) + ∑ j, π w.1 i j * (n j : ℂ)), w.2.2))

theorem dolbeaultTranslation_holomorphic (hπ : ContDiff ℂ ⊤ π) (m n : I) :
    ContDiff ℂ ⊤ (dolbeaultTranslation π m n) := by
  have h (i : Fin k) : ContDiff ℂ ⊤ (fun w : W => (m i : ℂ) + ∑ j, π w.1 i j * (n j : ℂ)) := by
    apply contDiff_const.add
    apply ContDiff.sum
    intro j _
    have hp : ContDiff ℂ ⊤ (fun w : W => π w.1 i j) :=
      (contDiff_pi.mp (contDiff_pi.mp (hπ.comp contDiff_fst) i) j)
    exact hp.mul contDiff_const
  exact contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).add (contDiff_pi.mpr h) |>.prodMk
    (contDiff_snd.comp contDiff_snd))

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
private theorem complex_latticeVector
    (hx : ∀ b, (periodMatrixParts (π b)).1 = X b)
    (hy : ∀ b, (periodMatrixParts (π b)).2 = (Y b).val) (b : E) (m n : I) :
    complexCotangentEquiv (latticeVector (familyYlin Y b) (X b).toLinearMap m n) =
      ((fun i => (m i : ℂ) + ∑ j, π b i j * (n j : ℂ)),0) := by
  apply Prod.ext
  · funext i
    apply Complex.ext
    · change (m i : ℝ) + X b (fun j => (n j : ℝ)) i =
        ((m i : ℂ) + ∑ j, π b i j * (n j : ℂ)).re
      rw [← hx b]
      simp [periodMatrixParts, matrixCoefficientPart,Complex.mul_re]
    · change (Y b).val (fun j => (n j : ℝ)) i =
        ((m i : ℂ) + ∑ j, π b i j * (n j : ℂ)).im
      rw [← hy b]
      simp [periodMatrixParts, matrixCoefficientPart,Complex.mul_im]
  · rfl

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem dolbeaultTranslation_preserves (hx : ∀ b, (periodMatrixParts (π b)).1 = X b)
    (hy : ∀ b, (periodMatrixParts (π b)).2 = (Y b).val) (m n : I) :
    dolbeaultQuotientMap X Y ∘ dolbeaultTranslation π m n = dolbeaultQuotientMap X Y := by
  funext w
  apply Quotient.sound
  apply (familyPeriodUnits_eq_iff X Y _ _).2
  refine ⟨rfl,m,n,?_⟩
  apply (complexCotangentEquiv (k := k)).injective
  change complexCotangentEquiv (complexCotangentEquiv.symm (dolbeaultTranslation π m n w).2) =
    complexCotangentEquiv (complexCotangentEquiv.symm w.2 + latticeVector
      (familyYlin Y w.1) (X w.1).toLinearMap m n)
  rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    complex_latticeVector π X Y hx hy]
  apply Prod.ext <;> simp [dolbeaultTranslation]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
private theorem dolbeaultTranslation_cancel (m n : I) (w : W) :
    dolbeaultTranslation π (-m) (-n) (dolbeaultTranslation π m n w) = w := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · funext i
      change w.2.1 i + ((m i : ℂ) + ∑ j, π w.1 i j * (n j : ℂ)) +
        (((-m) i : ℂ) + ∑ j, π w.1 i j * ((-n) j : ℂ)) = w.2.1 i
      simp only [Pi.neg_apply,Int.cast_neg,mul_neg,Finset.sum_neg_distrib]
      abel
    · rfl

/-- The inverse lattice translation has the opposite integer labels. -/
def dolbeaultTranslationHomeomorph (hπ : ContDiff ℂ ⊤ π) (m n : I) : W ≃ₜ W where
  toFun := dolbeaultTranslation π m n
  invFun := dolbeaultTranslation π (-m) (-n)
  left_inv := dolbeaultTranslation_cancel π m n
  right_inv w := by simpa only [neg_neg] using dolbeaultTranslation_cancel π (-m) (-n) w
  continuous_toFun := (dolbeaultTranslation_holomorphic π hπ m n).continuous
  continuous_invFun := (dolbeaultTranslation_holomorphic π hπ (-m) (-n)).continuous

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- Equality in the Dolbeault quotient is precisely a lattice translation
in the holomorphic cotangent coordinates. -/
theorem dolbeaultQuotientMap_eq_iff
    (hx : ∀ b, (periodMatrixParts (π b)).1 = X b)
    (hy : ∀ b, (periodMatrixParts (π b)).2 = (Y b).val) (v w : W) :
    dolbeaultQuotientMap X Y v = dolbeaultQuotientMap X Y w ↔
      ∃ m n : I, dolbeaultTranslation π m n v = w := by
  constructor
  · intro e
    have h₀ := Quotient.exact e.symm
    obtain ⟨e',m,n,e''⟩ := (familyPeriodUnits_eq_iff X Y _ _).1 h₀
    refine ⟨m,n,Prod.ext e'.symm ?_⟩
    have h := congrArg (complexCotangentEquiv (k := k)) e''
    change complexCotangentEquiv (complexCotangentEquiv.symm w.2) =
      complexCotangentEquiv (complexCotangentEquiv.symm v.2 + latticeVector
        (familyYlin Y v.1) (X v.1).toLinearMap m n) at h
    rw [map_add, LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
      complex_latticeVector π X Y hx hy] at h
    apply Prod.ext
    · simpa [dolbeaultTranslation] using congrArg (fun t : Z × Z => t.1) h.symm
    · simpa [dolbeaultTranslation] using congrArg (fun t : Z × Z => t.2) h.symm
  · rintro ⟨m,n,rfl⟩
    exact (congrFun (dolbeaultTranslation_preserves π X Y hx hy m n) v).symm

private theorem dolbeaultTranslation_transitive
    (hx : ∀ b, (periodMatrixParts (π b)).1 = X b)
    (hy : ∀ b, (periodMatrixParts (π b)).2 = (Y b).val)
    (hπ : ContDiff ℂ ⊤ π) (v w : W) (e : dolbeaultQuotientMap X Y v = dolbeaultQuotientMap X Y w) :
    ∃ g : W ≃ₜ W, ContDiff ℂ ⊤ g ∧ ContDiff ℂ ⊤ g.symm ∧
      dolbeaultQuotientMap X Y ∘ g = dolbeaultQuotientMap X Y ∧ g v = w := by
  obtain ⟨m,n,h⟩ := (dolbeaultQuotientMap_eq_iff π X Y hx hy v w).1 e
  exact ⟨dolbeaultTranslationHomeomorph π hπ m n,dolbeaultTranslation_holomorphic π hπ m n,
    dolbeaultTranslation_holomorphic π hπ (-m) (-n),dolbeaultTranslation_preserves π X Y hx hy m n,h⟩

/-- Dolbeault charts from holomorphic cotangent coordinates on the actual
quotient by the marked period lattice. -/
def dolbeaultChartedSpace (hX : Continuous X) (hY : Continuous Y) :
    ChartedSpace W (Quotient (Setoid.ker (familyPeriodUnits X Y))) :=
  HolomorphicQuotientAtlas.chartedSpace (dolbeaultQuotientMap_localHomeomorph X Y hX hY)
    (dolbeaultQuotientMap_surjective X Y)

theorem dolbeaultQuotient_manifold (hx : ∀ b, (periodMatrixParts (π b)).1 = X b)
    (hy : ∀ b, (periodMatrixParts (π b)).2 = (Y b).val) (hX : Continuous X) (hY : Continuous Y)
    (hπ : ContDiff ℂ ⊤ π) :
    letI := dolbeaultChartedSpace X Y hX hY
    IsManifold 𝓘(ℂ,W) ⊤ (Quotient (Setoid.ker (familyPeriodUnits X Y))) :=
  HolomorphicQuotientAtlas.isManifold (dolbeaultQuotientMap_localHomeomorph X Y hX hY)
    (dolbeaultQuotientMap_surjective X Y) (fun v w e => by
      obtain ⟨g,hg,_,he,hw⟩ := dolbeaultTranslation_transitive π X Y hx hy hπ v w e
      exact ⟨g,hg,he,hw⟩)

theorem dolbeaultQuotientMap_localDiffeomorph
    (hx : ∀ b, (periodMatrixParts (π b)).1 = X b)
    (hy : ∀ b, (periodMatrixParts (π b)).2 = (Y b).val) (hX : Continuous X) (hY : Continuous Y)
    (hπ : ContDiff ℂ ⊤ π) :
    letI := dolbeaultChartedSpace X Y hX hY
    IsLocalDiffeomorph 𝓘(ℂ,W) 𝓘(ℂ,W) ⊤ (dolbeaultQuotientMap X Y) :=
  HolomorphicQuotientAtlas.localDiffeomorph (dolbeaultQuotientMap_localHomeomorph X Y hX hY)
    (dolbeaultQuotientMap_surjective X Y) (dolbeaultTranslation_transitive π X Y hx hy hπ)

theorem dolbeaultQuotientMap_holomorphic
    (hx : ∀ b, (periodMatrixParts (π b)).1 = X b)
    (hy : ∀ b, (periodMatrixParts (π b)).2 = (Y b).val) (hX : Continuous X) (hY : Continuous Y)
    (hπ : ContDiff ℂ ⊤ π) :
    letI := dolbeaultChartedSpace X Y hX hY
    ContMDiff 𝓘(ℂ,W) 𝓘(ℂ,W) ⊤ (dolbeaultQuotientMap X Y) := by
  letI := dolbeaultChartedSpace X Y hX hY
  exact (dolbeaultQuotientMap_localDiffeomorph π X Y hx hy hX hY hπ).contMDiff

end NonlinearHodge.PaperGeometry.PeriodCoordinates
