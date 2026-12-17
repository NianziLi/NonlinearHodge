import ComplexFiberBundle.Geometry.PeriodMaps.IntegralScalarExtensionForCurves

/-! Functoriality on the flabby presentation of first higher direct images.
The coefficient map is applied to representatives before either quotient.
The sections here are those of the associated sheaf, including over opens
where there is no single global representative. -/
noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold TensorProduct
open NonlinearHodge.PaperGeometry.Submersion
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

def MapsCoeff (K : Cech.Coeff X A) (L : Cech.Coeff X B) (k : A →+ B) : Prop :=
  ∀ (x : X) (u : X → A), u ∈ K x → k ∘ u ∈ L x

namespace MapsCoeff
variable {K : Cech.Coeff X A} {L : Cech.Coeff X B} {M : Cech.Coeff X C}
  {k : A →+ B} {l : B →+ C}

omit [TopologicalSpace X] in
theorem comp (g : MapsCoeff L M l) (h : MapsCoeff K L k) : MapsCoeff K M (l.comp k) :=
  fun x u hu => g x _ (h x u hu)

omit [TopologicalSpace X] in
theorem identity (K : Cech.Coeff X A) : MapsCoeff K K (AddMonoidHom.id A) :=
  fun _ _ hu => hu

variable (h : MapsCoeff K L k)

def mapCode {U : Opens X} (a : Code K U) : Code L U where
  rep x := act id k (a.rep x)
  lift x hx := by
    obtain ⟨u,hu⟩ := a.lift x hx
    refine ⟨act id k u, ?_⟩
    filter_upwards [hu] with y hy
    rw [← map_sub]
    exact h y _ hy

theorem mapCode_rep {U : Opens X} (a : Code K U) (x y : X) :
    (h.mapCode a).rep x y = k (a.rep x y) := rfl

theorem mapCode_trim {U V : Opens X} (i : U ≤ V) (a : Code K V) :
    trim i (h.mapCode a) = h.mapCode (trim i a) := rfl

theorem mapCode_modulo {U : Opens X} {a b : Code K U} (hab : Modulo a b) :
    Modulo (h.mapCode a) (h.mapCode b) := by
  obtain ⟨u,hu⟩ := hab
  refine ⟨act id k u, fun x hx => ?_⟩
  change act id k (b.rep x) - act id k (a.rep x) - act id k u ∈ L x
  rw [← map_sub,← map_sub]
  exact h x _ (hu x hx)

def mapHOne (U : Opens X) : HOne K U → HOne L U :=
  Quot.lift (fun a => clQ (h.mapCode a))
    (fun _ _ hab => Quot.sound (h.mapCode_modulo hab))

theorem mapHOne_clQ {U : Opens X} (a : Code K U) :
    h.mapHOne U (clQ a) = clQ (h.mapCode a) := rfl

theorem mapHOne_res {U V : Opens X} (i : U ≤ V) (a : HOne K V) :
    resH i (h.mapHOne V a) = h.mapHOne U (resH i a) :=
  Quot.inductionOn a (fun _ => rfl)

variable (hf : Continuous f)

def mapGerm (s : S) : ContinuousGerm hf K s → ContinuousGerm hf L s := by
  refine Quot.lift (fun a : NeighborhoodClass hf K s =>
    openGerm hf L a.dom (h.mapHOne _ a.cls) a.mem) ?_
  rintro p q ⟨i,hi⟩
  apply Quot.sound
  exact ⟨i, (h.mapHOne_res (pre_le hf i) p.cls).trans
    (congrArg (h.mapHOne _) hi)⟩

theorem mapGerm_open {V : Opens S} (a : HOne K (preOpen hf V)) {s : S} (hs : s ∈ V) :
    h.mapGerm hf s (openGerm hf K V a hs) =
      openGerm hf L V (h.mapHOne _ a) hs := rfl

def mapSections (V : Opens S) (b : continuousSections hf K V) :
    continuousSections hf L V := by
  refine ⟨fun s => h.mapGerm hf s.val (b.val s), ?_⟩
  intro s
  obtain ⟨W,hw,a,ha⟩ := b.property s
  exact ⟨W,hw,h.mapHOne _ a, fun t ht =>
    congrArg (h.mapGerm hf t.val) (ha t ht)⟩

theorem mapSections_apply (V : Opens S) (b : continuousSections hf K V) (s : V) :
    (h.mapSections hf V b).val s = h.mapGerm hf s.val (b.val s) := rfl

theorem mapSections_eta (V : Opens S) (a : HOne K (preOpen hf V)) :
    h.mapSections hf V (continuousEta hf K V a) =
      continuousEta hf L V (h.mapHOne _ a) := rfl

theorem mapSections_res {U V : Opens S} (i : U ≤ V) (b : continuousSections hf K V) :
    continuousRes hf i (h.mapSections hf V b) =
      h.mapSections hf U (continuousRes hf i b) := rfl

section Composition
variable (g : MapsCoeff L M l)

theorem mapCode_comp {U : Opens X} (a : Code K U) :
    (g.comp h).mapCode a = g.mapCode (h.mapCode a) := rfl

theorem mapHOne_comp (U : Opens X) (a : HOne K U) :
    (g.comp h).mapHOne U a = g.mapHOne U (h.mapHOne U a) :=
  Quot.inductionOn a (fun _ => rfl)

theorem mapGerm_comp (s : S) (x : ContinuousGerm hf K s) :
    (g.comp h).mapGerm hf s x = g.mapGerm hf s (h.mapGerm hf s x) := by
  refine Quot.inductionOn x ?_
  rintro ⟨V,hs,a⟩
  exact Quot.inductionOn a (fun _ => rfl)

theorem mapSections_comp (V : Opens S) (b : continuousSections hf K V) :
    (g.comp h).mapSections hf V b = g.mapSections hf V (h.mapSections hf V b) := by
  apply Subtype.ext
  funext s
  exact mapGerm_comp h hf g s.val (b.val s)

end Composition

theorem mapHOne_id (K : Cech.Coeff X A) (U : Opens X) (a : HOne K U) :
    (identity K).mapHOne U a = a := Quot.inductionOn a (fun _ => rfl)

theorem mapGerm_id (K : Cech.Coeff X A) (s : S) (x : ContinuousGerm hf K s) :
    (identity K).mapGerm hf s x = x := by
  refine Quot.inductionOn x ?_
  rintro ⟨V,hs,a⟩
  exact Quot.inductionOn a (fun _ => rfl)

theorem mapSections_id (K : Cech.Coeff X A) (V : Opens S) (b : continuousSections hf K V) :
    (identity K).mapSections hf V b = b := by
  apply Subtype.ext
  funext s
  exact mapGerm_id hf K s.val (b.val s)

end MapsCoeff

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (D : Type) [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]

/-- Representatives of sections of the structure sheaf on the total space.
Regularity is neighborhood regularity of the germ, with no condition away from it. -/
def oxCoeff (D : Type) [NormedAddCommGroup D] [NormedSpace ℂ D]
    (X : Type) [TopologicalSpace X] [ChartedSpace D X] : Cech.Coeff X ℂ :=
  fun x =>
    { carrier := {u | ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ u y}
      zero_mem' := Eventually.of_forall fun _ => contMDiffAt_const
      add_mem' := by
        intro u v hu hv
        filter_upwards [hu,hv] with y hy hz
        exact hy.add hz
      neg_mem' := by
        intro u hu
        filter_upwards [hu] with y hy
        exact hy.neg }

/-- Equality with the intrinsic analytic germ predicate. -/
theorem oxCoeff_iff (x : X) (u : X → ℂ) :
    u ∈ oxCoeff D X x ↔ analyticGerms D x (↑u) :=
  (analyticGerms_iff D x u).symm

theorem oxSections_iff (U : Opens X) (u : X → ℂ) :
    (∀ x ∈ U, u ∈ oxCoeff D X x) ↔ ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ u U := by
  constructor
  · intro h x hx
    have hu : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ u y := h x hx
    exact hu.self_of_nhds.contMDiffWithinAt
  · intro h x hx
    exact (U.isOpen.eventually_mem hx).mono fun _ hy =>
      h.contMDiffAt (U.isOpen.mem_nhds hy)

/-- The coefficient map from the integral lattice to inverse-image scalars. -/
theorem integerToAnalytic (f : X → S) :
    MapsCoeff (invCoeff f integerGerms integerCoordinates)
      (invCoeff f (analyticGerms E) (analyticCoordinates E)) (Int.castRingHom ℂ).toAddMonoidHom :=
  fun x u hu => act_reg (f := f) (h := f) integerCoordinates (analyticCoordinates E)
    (e := id) continuous_id (g := id) (fun _ => rfl)
    (Int.castRingHom ℂ).toAddMonoidHom (analytic_int E S) x u hu

/-- Pulling a local holomorphic function back along the analytic family. -/
theorem analyticToOx (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) :
    MapsCoeff (invCoeff f (analyticGerms E) (analyticCoordinates E))
      (oxCoeff D X) (AddMonoidHom.id ℂ) := by
  intro x u hu
  obtain ⟨v,hv,he⟩ := hu
  have hv' := hf.continuous.continuousAt.eventually ((analyticGerms_iff E (f x) v).mp hv)
  change ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ u y
  filter_upwards [hv',he.eventually_nhds] with y hy hz
  exact (hy.comp y (hf y)).congr_of_eventuallyEq hz

/-- Independently define the integral inclusion by embedding the values of
a locally constant function into the complex numbers. -/
theorem integerToOx (hf : Continuous f) :
    MapsCoeff (invCoeff f integerGerms integerCoordinates)
      (oxCoeff D X) (Int.castRingHom ℂ).toAddMonoidHom := by
  intro x u hu
  obtain ⟨n,hn⟩ := (invCoeff_integer_iff hf x u).mp hu
  change ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ (fun z => (u z : ℂ)) y
  filter_upwards [hn.eventually_nhds] with y hy
  apply (contMDiffAt_const (c := (n : ℂ))).congr_of_eventuallyEq
  filter_upwards [hy] with z hz
  exact congrArg (fun m : ℤ => (m : ℂ)) hz

/-- The map on stalks constructed on representatives agrees with the
coefficient map of the integral scalar-extension theorem. -/
theorem integerToAnalytic_germ (p : Products f) (s : S) (x : lattice p s) :
    (integerToAnalytic E f).mapGerm p.cont s x = coefficient E p s x := by
  refine Quot.inductionOn x ?_
  rintro ⟨V,hs,a⟩
  exact Quot.inductionOn a (fun _ => rfl)

theorem integerToOx_germ (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (s : S)
    (x : ContinuousGerm hf.continuous (invCoeff f integerGerms integerCoordinates) s) :
    (integerToOx D hf.continuous).mapGerm hf.continuous s x =
    (analyticToOx E D hf).mapGerm hf.continuous s
      ((integerToAnalytic E f).mapGerm hf.continuous s x) :=
  MapsCoeff.mapGerm_comp (integerToAnalytic E f) hf.continuous (analyticToOx E D hf) s x

theorem integerToOx_sections (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (V : Opens S)
    (b : continuousSections hf.continuous (invCoeff f integerGerms integerCoordinates) V) :
    (integerToOx D hf.continuous).mapSections hf.continuous V b =
      (analyticToOx E D hf).mapSections hf.continuous V
        ((integerToAnalytic E f).mapSections hf.continuous V b) :=
  MapsCoeff.mapSections_comp (integerToAnalytic E f) hf.continuous (analyticToOx E D hf) V b

/-- On the lattice the comparison obtained after extension of scalars is
induced by the actual coefficient inclusion on the total space. -/
theorem scalarMap_integerToOx (p : Products f) (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)
    (s : S) (x : lattice p s) :
    (analyticToOx E D hf).mapGerm p.cont s
      (scalarMap E p s ((1 : AnalyticStalk E s) ⊗ₜ[ℤ] x)) =
      (integerToOx D p.cont).mapGerm p.cont s x := by
  rw [scalarMap_tmul, one_smul, ← integerToAnalytic_germ]
  exact (integerToOx_germ E D hf s x).symm

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
