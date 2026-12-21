import NonlinearBKNMorphism.Cohomology.KodairaSpencer.SplittingCochains
import NonlinearBKNMorphism.Cohomology.Sheaves.TangentSheafExactness

/-!
# The connecting map on all global holomorphic endomorphisms

Given an endomorphism `t` of the pulled back tangent bundle, the local lifts
are `σᵢ ∘ t` in Hom(f*TS,TX). The differences on overlaps are vertical. This
construction involves only local splittings and holomorphic sections, and
specializes at the identity to the cocycle used to define the tangent class.
-/

noncomputable section

namespace NonlinearHodge.PaperGeometry.TangentConnecting

open TopologicalSpace CoverDolbeault SplittingCochains
open scoped Manifold

universe u

variable {X S E B : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {ι : Type*} {f : X → S}


abbrev Sequence (f : X → S) :=
  TangentSheaves.HolomorphicSequence (X := TopCat.of X)
    (E := fun x => TangentSpace 𝓘(ℂ, E) x)
    (B := fun x => TangentSpace 𝓘(ℂ, B) (f x))
    (TangentSequence.projection (E := E) (B := B) f)

variable (H : Forms (Ambient (E := E) (B := B) f)) (seq : Sequence (E := E) (B := B) f)

/-- The two presentations use the same holomorphic ambient sections. Composition
of a holomorphic Hom section with a holomorphic endomorphism on the same open
is holomorphic. Both laws are independent of the extension class. -/
structure RegularPrecomposition : Prop where
  ambient {V : Opens X} (s : Raw (Ambient (E := E) (B := B) f) V) :
    s ∈ H.regular V ↔ seq.ambient.pred (U := V) s
  precomp (V : Opens X) (a : seq.ambient.sections V) (b : seq.base.sections V) :
    seq.ambient.pred (U := V) (fun x : V => (a.val x).comp (b.val x))

theorem RegularPrecomposition.preserve {H : Forms (Ambient (E := E) (B := B) f)}
    {seq : Sequence (E := E) (B := B) f} (comp : RegularPrecomposition H seq)
    (V : Opens X) (s : Raw (Ambient (E := E) (B := B) f) V) (hs : s ∈ H.regular V)
    (t : seq.base.sections ⊤) :
    (fun x : V => (s x).comp (t.val ⟨x.val, trivial⟩)) ∈ H.regular V :=
  (comp.ambient _).2 (comp.precomp V ⟨s, (comp.ambient s).1 hs⟩
    (seq.base.presheaf.map (CategoryTheory.homOfLE (show V ≤ ⊤ from le_top)).op t))

variable {H : Forms (Ambient (E := E) (B := B) f)} {U : OpenCover X ι} {M : Forms (Ambient (E := E) (B := B) f)}
variable (hHM : ∀ V : Opens X, H.regular V ≤ M.regular V)
variable (σ : LocalSplittings (E := E) (B := B) (f := f) U H)
variable (compose : RegularPrecomposition H seq)

/-- Lift t on the i-th open by precomposition with its coordinate splitting. -/
def localLift (t : seq.base.sections ⊤) (i : ι) (x : U.U i) : Ambient (E := E) (B := B) f x.val :=
  (σ.lift i x).val.comp (t.val ⟨x.val, trivial⟩)

include compose in
theorem localLift_regular (t : seq.base.sections ⊤) (i : ι) :
    localLift seq σ t i ∈ H.regular (U.U i) :=
  compose.preserve (U.U i) _ (σ.regular i) t

theorem projection_localLift (t : seq.base.sections ⊤) (i : ι) (x : U.U i) :
    (TangentSequence.projection (E := E) (B := B) f x.val).comp (localLift seq σ t i x) = t.val ⟨x.val, trivial⟩ :=
  LinearMap.ext fun v => (σ.lift i x).property (t.val ⟨x.val, trivial⟩ v)

/-- The construction is an actual section of the middle sheaf, and projects
to the restriction of t on the open. -/
def sheafLift (t : seq.base.sections ⊤) (i : ι) : seq.ambient.sections (U.U i) :=
  ⟨localLift seq σ t i, (compose.ambient _).1 (localLift_regular seq σ compose t i)⟩

theorem sheafLift_projects (t : seq.base.sections ⊤) (i : ι) (x : U.U i) :
    (seq.projection.hom.app (Opposite.op (U.U i)) (sheafLift seq σ compose t i)).val x =
      t.val ⟨x.val, trivial⟩ :=
  projection_localLift seq σ t i x

include σ compose in
/-- The same regularity law and the same chart splittings used to compute
the connecting map already imply short exactness of the sheaves. -/
theorem shortExact
    [CategoryTheory.HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}] :
    seq.shortComplex.ShortExact :=
  seq.shortExact_of_splittings U.U U.covers
    (fun i => ⟨fun x => (σ.lift i x).val, (compose.ambient _).1 (σ.regular i)⟩)
    (fun i x => LinearMap.ext fun v => (σ.lift i x).property v) compose.precomp

/-- The Čech connecting cocycle with signs cᵗᵢⱼ = (σⱼ − σᵢ) ∘ t. -/
def cocycleOf (t : seq.base.sections ⊤) : C1 (verticalForms (E := E) (B := B) (f := f) M) U :=
  fun i j =>
    ⟨fun x => ((cocycle hHM σ i j).val x).comp (t.val ⟨x.val, trivial⟩), by
      apply hHM _
      exact compose.preserve _ _ (cocycle_is_holomorphic hHM σ i j) t⟩

theorem cocycleOf_is_difference (t : seq.base.sections ⊤) (i j : ι) (x : ↥(U.U i ⊓ U.U j)) :
    (toAmbient (E := E) (B := B) (f := f) _ (cocycleOf seq hHM σ compose t i j).val) x =
      localLift seq σ t j ⟨x.val, x.property.2⟩ -
      localLift seq σ t i ⟨x.val, x.property.1⟩ := by
  apply LinearMap.ext
  intro v
  rfl

theorem cocycleOf_closed (t : seq.base.sections ⊤) :
    delta1 (verticalForms (E := E) (B := B) (f := f) M) U (cocycleOf seq hHM σ compose t) = 0 := by
  funext i j k
  apply Subtype.ext
  funext x
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  let w := (t.val ⟨x.val, trivial⟩) v
  change (((σ.lift k _).val w - (σ.lift j _).val w) -
    ((σ.lift k _).val w - (σ.lift i _).val w)) +
    ((σ.lift j _).val w - (σ.lift i _).val w) = 0
  abel

variable {G K : X → Type*}
  [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)]
  [∀ x, AddCommGroup (K x)] [∀ x, Module ℂ (K x)]
  {Q : Forms G} {T : Forms K}
variable (D : DolbeaultData (verticalForms (E := E) (B := B) (f := f) M) Q T)
variable (hol : KillsHolomorphic D H)

include hol in
theorem cocycleOf_holomorphic (t : seq.base.sections ⊤) :
    (bicomplex U D).dbar10 (cocycleOf seq hHM σ compose t) = 0 := by
  funext i j
  apply hol
  exact compose.preserve _ _ (cocycle_is_holomorphic hHM σ i j) t

/-- The connecting map calculated by local lifts for every holomorphic
endomorphism of f*TS. Subsequent comparison to derived sheaf cohomology can
ask for naturality on the entire group of global sections. -/
def connecting (t : seq.base.sections ⊤) : Extension.H1 (bicomplex U D) :=
  Extension.cechClass (bicomplex U D) (cocycleOf seq hHM σ compose t) (cocycleOf_closed seq hHM σ compose t)
    (cocycleOf_holomorphic seq hHM σ compose D hol t)

/-- The local lifting calculation at the genuine identity section. -/
theorem connecting_identity :
    connecting seq hHM σ compose D hol seq.identity = extensionClass hHM σ D hol := by
  rfl

/-- Any two holomorphic choices of local lifts give the same connecting class
for t. The boundary is generated by (σ'ᵢ − σᵢ) ∘ t. -/
theorem connecting_independent (σ' : LocalSplittings (E := E) (B := B) (f := f) U H) (t : seq.base.sections ⊤) :
    connecting seq hHM σ compose D hol t = connecting seq hHM σ' compose D hol t := by
  let a (i : ι) (x : U.U i) :=
    (Splittings.difference (σ.lift i x) (σ'.lift i x)).comp (t.val ⟨x.val, trivial⟩)
  have ha (i : ι) : toAmbient (E := E) (B := B) (f := f) (U.U i) (a i) ∈ H.regular (U.U i) := by
    have hh := (H.regular (U.U i)).sub_mem (σ'.regular i) (σ.regular i)
    exact compose.preserve _ _ hh t
  let primitive : C0 (verticalForms (E := E) (B := B) (f := f) M) U := fun i => ⟨a i, hHM _ (ha i)⟩
  apply Extension.cechClass_change (bicomplex U D) _ _ _ _ primitive
  · funext i j
    apply Subtype.ext
    funext x
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    let w := (t.val ⟨x.val, trivial⟩) v
    change ((σ'.lift j _).val w - (σ'.lift i _).val w) -
      ((σ.lift j _).val w - (σ.lift i _).val w) =
      ((σ'.lift j _).val w - (σ.lift j _).val w) -
      ((σ'.lift i _).val w - (σ.lift i _).val w)
    abel
  · exact funext fun i => hol _ (primitive i) (ha i)

end NonlinearHodge.PaperGeometry.TangentConnecting
