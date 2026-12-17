import ComplexFiberBundle.Geometry.HarmonicMetrics.SimpsonGaugeFrames

/-! # Passage from an admissible span to its component cover, Proposition 5.22 -/

noncomputable section
open CategoryTheory

namespace NonlinearHodge.PaperGeometry.AdmissiblePresentations

universe u

variable {Γ : Type u} [Group Γ] (R : Groups Γ)

/-- The identity component of a reductive algebraic group, with the two
topologies used in the proof kept distinct. Openness refers to the
Zariski topology, and the manifold is its analytic realization. The
construction works for any Zariski-open subgroup of finite index. -/
structure ComponentModel (i : R.Index) where
  subgroup : Subgroup (R.G i)
  finiteIndex : subgroup.FiniteIndex
  isOpen : IsOpen (subgroup : Set (R.G i))
  manifold : ComplexManifold.{u}
  [group : Group manifold.carrier]
  identify : manifold.carrier ≃* subgroup

attribute [instance] ComponentModel.group

variable {R} {i : R.Index} (C : ComponentModel R i)

/-- The deck subgroup of the component cover. -/
def ComponentModel.deckSubgroup : Subgroup Γ := C.subgroup.comap (R.ρ i)

instance : C.deckSubgroup.FiniteIndex := by
  letI := C.finiteIndex
  exact Suspension.finiteIndex_monodromy_comap (R.ρ i) C.subgroup

/-- Restricted monodromy with values in the analytic component group. -/
def ComponentModel.monodromy : C.deckSubgroup →* C.manifold.carrier :=
  C.identify.symm.toMonoidHom.comp (Suspension.restrictedMonodromy (R.ρ i) C.subgroup)

/-- Its density is measured in the Zariski topology on the component. -/
theorem ComponentModel.monodromy_dense (dense : DenseRange (R.ρ i)) :
    DenseRange (fun γ => C.identify (C.monodromy γ)) := by
  change DenseRange (fun γ =>
    C.identify (C.identify.symm (Suspension.restrictedMonodromy (R.ρ i) C.subgroup γ)))
  simpa only [MulEquiv.apply_symm_apply] using
    Suspension.restrictedMonodromy_dense (R.ρ i) C.subgroup dense C.isOpen

/-- A structure-group homomorphism restricted to the analytic component. -/
def ComponentModel.project {j : R.Index} (a : R.G i →* R.G j) :
    C.manifold.carrier →* R.G j :=
  a.comp (C.subgroup.subtype.comp C.identify.toMonoidHom)

theorem ComponentModel.project_monodromy {j : R.Index} (a : R.G i →* R.G j)
    (ha : R.permitted a) :
    (C.project a).comp C.monodromy = (R.ρ j).comp C.deckSubgroup.subtype := by
  ext γ
  change a ((C.identify (C.identify.symm
      (Suspension.restrictedMonodromy (R.ρ i) C.subgroup γ))).val) = R.ρ j γ.val
  rw [MulEquiv.apply_symm_apply]
  exact DFunLike.congr_fun (R.commutes a ha) γ.val

section Cover

variable {E : Type u} [MulAction Γ E] [TopologicalSpace E] [ContinuousConstSMul Γ E]
variable {S : ComplexManifold.{u}} {p : E → S.carrier} (cover : IsCoveringMap p)
  (inv : ∀ (g : Γ) (e : E), p (g • e) = p e)
  (free : ∀ (e : E) (g h : Γ), g • e = h • e → g = h)
  (onto : Function.Surjective p) (transitive : ∀ a b : E, p a = p b → ∃ g : Γ, g • a = b)
  [∀ A : Object R, Nonempty A.fiber.carrier]
variable (obj : Object R → HiggsMorphisms.Object S)
  (identify : ∀ A : Object R, Suspended R E A ≃ₜ (obj A).total.carrier)
  (over : ∀ (A : Object R) (e : E) (y : A.fiber.carrier),
    (obj A).projection (identify A (Quotient.mk _ (e,y))) = p e)

local notation "Endpoint" => InducedEndpoint R cover inv free onto transitive obj identify over

/-- On the cover selected by a witness, the equivariance needed in the
induced gauge charts follows from that witness. The two projections in
the local coordinate data are those used by the common reduction. -/
theorem commonHarmonicComparison_of_spanCoordinates {A B : Object R} (f : A ⟶ B)
    (a : R.G i →* R.G A.i) (b : R.G i →* R.G B.i)
    (equivariant : ∀ h y, f.map (a h • y) = b h • f.map y)
    (P : Endpoint C.deckSubgroup A) (Q : Endpoint C.deckSubgroup B)
    (frames : ∀ x, Nonempty (InducedGaugeCoordinatesAt cover inv free onto transitive
      obj identify over C.deckSubgroup f P Q (C.project a) (C.project b) x)) :
    CommonHarmonicComparison R cover inv free onto transitive obj identify over f := by
  apply commonHarmonicComparison_of_inducedGaugeFrames (P := P) (Q := Q)
  intro x
  obtain ⟨F⟩ := frames x
  exact ⟨C.manifold, C.group, ⟨{
    p₁ := C.project a
    p₂ := C.project b
    equivariant := fun h y => equivariant (C.identify h).val y
    localData := F }⟩⟩

variable (components : ∀ i, DenseRange (R.ρ i) → ComponentModel R i)

/-- Analytic input after choosing a dense admissible span. Its subgroup
determines the base cover, and the restricted span homomorphisms
determine the groups used in both local gauge extensions. -/
def SpanReductionCoordinates : Prop :=
  ∀ {A B : Object R} (f : A ⟶ B) {i : R.Index} (dense : DenseRange (R.ρ i))
    (a : R.G i →* R.G A.i) (b : R.G i →* R.G B.i),
    R.permitted a → R.permitted b →
    (∀ h y, f.map (a h • y) = b h • f.map y) →
    let C := components i dense
    ∃ (P : Endpoint C.deckSubgroup A) (Q : Endpoint C.deckSubgroup B),
      ∀ x, Nonempty (InducedGaugeCoordinatesAt cover inv free onto transitive
        obj identify over C.deckSubgroup f P Q (C.project a) (C.project b) x)

variable (geometry : SpanReductionCoordinates cover inv free onto transitive obj identify over
  components)

include geometry in
theorem commonHarmonicComparison_of_admissible {A B : Object R} (f : A ⟶ B) :
    CommonHarmonicComparison R cover inv free onto transitive obj identify over f := by
  obtain ⟨i, a, b, dense, ha, hb, equivariant⟩ := f.admissible.exists_dense_span R
  obtain ⟨P, Q, frames⟩ := geometry f dense a b ha hb equivariant
  exact commonHarmonicComparison_of_spanCoordinates (components i dense)
    cover inv free onto transitive obj identify over f a b equivariant P Q frames

/-- The faithful functor with the common cover and its projections
obtained from the admissibility of each morphism. -/
abbrev simpsonFromAdmissibleSpans : Object R ⥤ HiggsMorphisms.Object S :=
  simpsonFromFiniteCovers R cover inv free onto transitive obj identify over
    (fun f => commonHarmonicComparison_of_admissible cover inv free onto transitive
      obj identify over components geometry f)

/-- The functor uses the original flat morphism on suspension representatives. -/
theorem simpsonFromAdmissibleSpans_map_mk {A B : Object R} (f : A ⟶ B)
    (e : E) (y : A.fiber.carrier) :
    ((simpsonFromAdmissibleSpans cover inv free onto transitive obj identify over
      components geometry).map f).map (identify A (Quotient.mk _ (e,y))) =
      identify B (Quotient.mk _ (e,f.map y)) := by
  change higgsUnderlying R obj (fun A => (identify A).toEquiv) f
    (identify A (Quotient.mk _ (e,y))) = _
  exact congrArg (fun z => identify B (suspendedMap R f z))
    ((identify A).symm_apply_apply (Quotient.mk _ (e,y)))

theorem simpsonFromAdmissibleSpans_faithful (e : E) :
    (simpsonFromAdmissibleSpans cover inv free onto transitive obj identify over
      components geometry).Faithful :=
  simpsonFromFiniteCovers_faithful R cover inv free onto transitive obj identify over
    (fun f => commonHarmonicComparison_of_admissible cover inv free onto transitive
      obj identify over components geometry f) e

end Cover

end NonlinearHodge.PaperGeometry.AdmissiblePresentations
