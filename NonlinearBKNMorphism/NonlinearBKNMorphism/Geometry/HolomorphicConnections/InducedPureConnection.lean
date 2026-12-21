import NonlinearBKNMorphism.Geometry.HolomorphicConnections.VerticalConnectionCoordinates

noncomputable section
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry.ComplexConnections
namespace NzLean.DifferentialGeometry.Bundle214
universe v

section Geometry

variable {B V : Type v} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    {X : Type*} [TopologicalSpace X] [ChartedSpace (B × V) X]
    {S : Type*} [TopologicalSpace S] [ChartedSpace B S]

/-- The real differential takes values in the underlying real space
of the base tangent, which is definitionally the model space B. -/
def bundleD (f : X → S) (x : X) : RealT B V x →ₗ[ℝ] B :=
  (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B) f x).toLinearMap

def baseD (s : OpenPartialHomeomorph S B) (y : S) : B →ₗ[ℂ] B :=
  (mfderiv 𝓘(ℂ, B) 𝓘(ℂ, B) s y).toLinearMap

def fiberD (c : OpenPartialHomeomorph X (B × V)) (x : X) : RealT B V x →ₗ[ℝ] V :=
  (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, V) (fun y => (c y).2) x).toLinearMap

/-- The adapted coordinates of §2, Connections. The base coordinates
are holomorphic and nonsingular. The fiber coordinates satisfy the
Cauchy–Riemann equation on the actual vertical tangent. Together they
are a smooth coordinate chart in which f is the first projection. -/
structure Adapted (f : X → S)
    (J : (x : X) → (bundleD (B := B) (V := V) f x).ker →ₗ[ℝ]
      (bundleD (B := B) (V := V) f x).ker) where
  total : OpenPartialHomeomorph X (B × V)
  base : OpenPartialHomeomorph S B
  total_smooth : ContMDiffOn 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ total total.source
  total_inverse : ContMDiffOn 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ total.symm total.target
  base_holomorphic : ContMDiffOn 𝓘(ℂ, B) 𝓘(ℂ, B) ∞ base base.source
  base_inverse : ContMDiffOn 𝓘(ℂ, B) 𝓘(ℂ, B) ∞ base.symm base.target
  base_regular : ∀ y ∈ base.source, Function.Bijective (baseD base y)
  lies_over : ∀ x ∈ total.source, f x ∈ base.source
  projection : ∀ x ∈ total.source, (total x).1 = base (f x)
  fiber_holomorphic : ∀ x ∈ total.source,
    ∀ k : (bundleD (B := B) (V := V) f x).ker,
      fiberD total x (J x k).val = Complex.I • fiberD total x k.val

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace V Y]

/-- A smooth bundle trivialization over U. The two domain equalities
require a diffeomorphism from the entire inverse image of U onto
U times the fixed typical fiber Y. Smoothness in both directions is
written in the product charts of S and Y, on their full intersections
with the domains of the maps. These product charts cover S × Y. -/
structure SmoothTrivialization (f : X → S) (U : Set S)
    (e : OpenPartialHomeomorph X (S × Y)) : Prop where
  open_base : IsOpen U
  source_eq : e.source = f ⁻¹' U
  target_eq : e.target = U ×ˢ (Set.univ : Set Y)
  over_base : ∀ x ∈ e.source, (e x).1 = f x
  forward_smooth : ∀ (s : S) (y : Y),
    ContMDiffOn 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞
      (fun x : X => ((chartAt B s) ((e x).1), (chartAt V y) ((e x).2)))
      {x : X | x ∈ e.source ∧ (e x).1 ∈ (chartAt B s).source ∧
        (e x).2 ∈ (chartAt V y).source}
  inverse_smooth : ∀ (s : S) (y : Y),
    ContMDiffOn 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞
      (fun w : B × V => e.symm ((chartAt B s).symm w.1, (chartAt V y).symm w.2))
      {w : B × V | w.1 ∈ (chartAt B s).target ∧ w.2 ∈ (chartAt V y).target ∧
        ((chartAt B s).symm w.1, (chartAt V y).symm w.2) ∈ e.target}

/-- The complex fiber bundle of §2. Its underlying smooth bundle has
one typical fiber Y and a smooth trivialization over a neighborhood
of every base point. Relative integrability is expressed by the
adapted atlas for J. The smooth trivializations need not preserve J,
allowing the complex structures of the fibers to vary. -/
structure ComplexFiberBundle (f : X → S) where
  smooth : ContMDiff 𝓘(ℝ, B × V) 𝓘(ℝ, B) ∞ f
  fiber_manifold : IsManifold 𝓘(ℝ, V) ∞ Y
  fiber_nonempty : Nonempty Y
  trivializations : ∀ s : S, ∃ (U : Set S) (e : OpenPartialHomeomorph X (S × Y)),
    s ∈ U ∧ SmoothTrivialization (B := B) (V := V) f U e
  J : (x : X) → (bundleD (B := B) (V := V) f x).ker →ₗ[ℝ]
    (bundleD (B := B) (V := V) f x).ker
  square : ∀ x k, J x (J x k) = -k
  cover : ∀ x, ∃ c : Adapted (B := B) (V := V) f J, x ∈ c.total.source

variable {f : X → S} (G : ComplexFiberBundle (B := B) (V := V) (Y := Y) f)

abbrev Coord := Adapted (B := B) (V := V) f G.J

abbrev proj (_G : ComplexFiberBundle (B := B) (V := V) (Y := Y) f) (x : X) :=
  bundleD (B := B) (V := V) f x

/-- Pullbacks of the base tangent and its conjugate. The type B is
definitionally TangentSpace 𝓘(ℂ,B) (f x) in the manifold library. -/
abbrev Lift10 (_G : ComplexFiberBundle (B := B) (V := V) (Y := Y) f) :=
  (x : X) → B →ₗ[ℂ] CVec (RealT B V x)

abbrev Lift01 (_G : ComplexFiberBundle (B := B) (V := V) (Y := Y) f) :=
  (x : X) → Conj B →ₗ[ℂ] CVec (RealT B V x)

abbrev EndField (_G : ComplexFiberBundle (B := B) (V := V) (Y := Y) f) :=
  (x : X) → RealT B V x →ₗ[ℝ] RealT B V x

def vertical01 (x : X) : Submodule ℂ (CVec (RealT B V x)) :=
  antiVertical (proj G x) (G.J x) (G.square x)

/-- The base coordinate frame uses the holomorphic chart derivative
and its inverse on tangent vectors. -/
def baseFrame (c : Coord G) (x : X) (hx : x ∈ c.total.source) : B ≃ₗ[ℂ] B :=
  LinearEquiv.ofBijective (baseD c.base (f x))
    (c.base_regular (f x) (c.lies_over x hx))

/-- Four components of a complexified tangent in adapted coordinates.
The base covectors are pulled back along df. -/
def localVector (c : Coord G) (x : X) (z : CVec (RealT B V x)) :
    SplitComplexification (B × V) :=
  ((baseD c.base (f x) (readCoord (proj G x) z), readCoord (fiberD c.total x) z),
   toConj (baseD c.base (f x) (readCoord (proj G x) (barV z)),
     readCoord (fiberD c.total x) (barV z)))

/-- Smooth local coefficients in every adapted coordinate system.
The variable in B is the coordinate of the input tangent. -/
def SmoothBlock (a : (x : X) → B → CVec (RealT B V x)) : Prop :=
  ∀ c : Coord G, ∃ g : (B × V) × B → V,
    ContDiffOn ℝ ∞ g (c.total.target ×ˢ Set.univ) ∧
    ∀ x ∈ c.total.source, ∀ b : B,
      readCoord (fiberD c.total x) (a x b) = g (c.total x, baseD c.base (f x) b)

/-- A smooth complex-linear splitting over the (1,0) base tangent. -/
def IsLift10 (p : Lift10 G) : Prop :=
  (∀ x (b : B), cMap (proj G x) (p x b) = incl10 b) ∧
  SmoothBlock G (fun x b => p x b) ∧
  SmoothBlock G (fun x b => barV (p x b))

/-- A smooth complex-linear splitting over the (0,1) base tangent. -/
def IsLift01 (q : Lift01 G) : Prop :=
  (∀ x (b : B), cMap (proj G x) (q x (toConj b)) = incl01 b) ∧
  SmoothBlock G (fun x b => q x (toConj b)) ∧
  SmoothBlock G (fun x b => barV (q x (toConj b)))

def Assembled (p : Lift10 G) (q : Lift01 G) (r : Lift10 G) : Prop :=
  ∀ x (b : B), Fits (vertical01 G x) (p x b) (q x (toConj b)) (r x b)

/-- The two transformation calculations of Lemma 2.14, evaluated
on the differential of an arbitrary adapted fiber coordinate z'.
The second calculation takes place after conjugating the lift. -/
lemma coefficient_laws (p : Lift10 G) (q : Lift01 G) (r : Lift10 G)
    (hm : Assembled G p q r) (c : Coord G) (x : X) (hx : x ∈ c.total.source)
    (b : B) :
    readCoord (fiberD c.total x) (r x b) = readCoord (fiberD c.total x) (p x b) ∧
    readCoord (fiberD c.total x) (barV (r x b)) =
      readCoord (fiberD c.total x) (q x (toConj b)) := by
  exact ⟨read_same (proj G x) (G.J x) (G.square x) (fiberD c.total x)
      (c.fiber_holomorphic x hx) _ _ (hm x b).1,
    read_same (proj G x) (G.J x) (G.square x) (fiberD c.total x)
      (c.fiber_holomorphic x hx) _ _ (hm x b).2⟩

lemma assembled_is_lift (p : Lift10 G) (q : Lift01 G) (r : Lift10 G)
    (hp : IsLift10 G p) (hq : IsLift01 G q) (hm : Assembled G p q r) :
    IsLift10 G r := by
  refine ⟨?_, ?_, ?_⟩
  · intro x b
    have h := vertical_killed (proj G x) (G.J x) (G.square x) _ (hm x b).1
    rw [map_sub, sub_eq_zero, hp.1 x b] at h
    exact h
  · intro c
    obtain ⟨g,hg,he⟩ := hp.2.1 c
    exact ⟨g,hg,fun x hx b =>
      (coefficient_laws G p q r hm c x hx b).1.trans (he x hx b)⟩
  · intro c
    obtain ⟨g,hg,he⟩ := hq.2.1 c
    exact ⟨g,hg,fun x hx b =>
      (coefficient_laws G p q r hm c x hx b).2.trans (he x hx b)⟩

/-- The displayed local formula of Lemma 2.14 on arbitrary base
vectors. The final toConj expresses the conjugate coefficient in
the conjugate coordinate basis. -/
def ChartFormula (p : Lift10 G) (q : Lift01 G) (r : Lift10 G)
    (c : Coord G) (x : X) : Prop :=
  ∀ b : B, localVector G c x (r x b) =
    ((baseD c.base (f x) b, readCoord (fiberD c.total x) (p x b)),
     toConj (0, readCoord (fiberD c.total x) (q x (toConj b))))

/-- The formula holds in all adapted charts and covers the whole
inverse image of each member of a smooth bundle trivializing cover.
On overlaps u is a vector in the primed chart j and v is its
coordinate in chart i, given by the inverse base Jacobian.
Taking coordinate basis vectors gives the indexed transformation law. -/
def LocalFormula (p : Lift10 G) (q : Lift01 G) (r : Lift10 G) : Prop :=
  (∀ (c : Coord G) (x : X), x ∈ c.total.source → ChartFormula G p q r c x) ∧
  (∀ s : S, ∃ (U : Set S) (e : OpenPartialHomeomorph X (S × Y)),
    s ∈ U ∧ SmoothTrivialization (B := B) (V := V) f U e ∧
    ∀ x : X, f x ∈ U → x ∈ e.source ∧
      ∃ c : Coord G, x ∈ c.total.source ∧ ChartFormula G p q r c x) ∧
  ∀ (i j : Coord G) (x : X) (hi : x ∈ i.total.source) (hj : x ∈ j.total.source)
    (u : B),
    let b := (baseFrame G j x hj).symm u
    let v := baseFrame G i x hi b
    localVector G j x (r x b) =
      ((u, readCoord (fiberD j.total x) (p x ((baseFrame G i x hi).symm v))),
       toConj (0, readCoord (fiberD j.total x)
         (q x (toConj ((baseFrame G i x hi).symm v)))))

lemma assembled_formula (p : Lift10 G) (q : Lift01 G) (r : Lift10 G)
    (hr : IsLift10 G r) (hm : Assembled G p q r) : LocalFormula G p q r := by
  have hlocal (c : Coord G) (x : X) (hx : x ∈ c.total.source) (b : B) :
      localVector G c x (r x b) =
        ((baseD c.base (f x) b, readCoord (fiberD c.total x) (p x b)),
         toConj (0, readCoord (fiberD c.total x) (q x (toConj b)))) := by
    have hb := read10 (proj G x) (hr.1 x b)
    have hc := coefficient_laws G p q r hm c x hx b
    unfold localVector
    rw [hb.1, hb.2, map_zero, hc.1, hc.2]
  refine ⟨?_, ?_, ?_⟩
  · intro c x hx
    exact hlocal c x hx
  · intro s
    obtain ⟨U,e,hs,ht⟩ := G.trivializations s
    refine ⟨U,e,hs,ht,?_⟩
    intro x hx
    obtain ⟨c,hc⟩ := G.cover x
    refine ⟨?_,c,hc,hlocal c x hc⟩
    rw [ht.source_eq]
    exact hx
  · intro i j x hi hj u b v
    have hv : (baseFrame G i x hi).symm v = b :=
      (baseFrame G i x hi).symm_apply_apply b
    have hb : baseD j.base (f x) b = u := (baseFrame G j x hj).apply_symm_apply u
    rw [hv, hlocal j x hj b, hb]

/-- The quotient has kernel the conjugate vertical tangent. Every
representative of the induced operator projects to the prescribed
base tangent and has the displayed smooth coordinate expression in
the project's quotientProjection. -/
def SmoothDolbeault (q : Lift01 G) : Prop :=
  (∀ x, LinearMap.ker ((vertical01 G x).mkQ) = vertical01 G x) ∧
  (∀ (x : X) (b : B) (z : CVec (RealT B V x)),
    (vertical01 G x).mkQ z = quotientLift (vertical01 G x) (q x) (toConj b) →
      cMap (proj G x) z = incl01 b) ∧
  ∀ c : Coord G, ∃ g : (B × V) × B → V,
    ContDiffOn ℝ ∞ g (c.total.target ×ˢ Set.univ) ∧
    ∀ (x : X) (_ : x ∈ c.total.source) (b : B) (z : CVec (RealT B V x)),
      (vertical01 G x).mkQ z = quotientLift (vertical01 G x) (q x) (toConj b) →
      quotientProjection (LinearMap.fst ℂ B V) (localVector G c x z) =
        ((0, g (c.total x, baseD c.base (f x) b)), toConj (baseD c.base (f x) b))

lemma smooth_quotient (q : Lift01 G) (hq : IsLift01 G q) : SmoothDolbeault G q := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [Submodule.ker_mkQ]
  · intro x b z hz
    have h := (quotient_eq_iff (vertical01 G x) z (q x (toConj b))).mp hz
    exact over01 (proj G x) (G.J x) (G.square x) (q x) (hq.1 x) b z h
  · intro c
    obtain ⟨g,hg,he⟩ := hq.2.1 c
    refine ⟨g,hg,?_⟩
    intro x hx b z hz
    have h := (quotient_eq_iff (vertical01 G x) z (q x (toConj b))).mp hz
    have hb := read01 (proj G x)
      (over01 (proj G x) (G.J x) (G.square x) (q x) (hq.1 x) b z h)
    have hv := read_same (proj G x) (G.J x) (G.square x) (fiberD c.total x)
      (c.fiber_holomorphic x hx) z (q x (toConj b)) h
    have hv' := hv.trans (he x hx b)
    change ((baseD c.base (f x) (readCoord (proj G x) z),
      readCoord (fiberD c.total x) z),
      toConj (baseD c.base (f x) (readCoord (proj G x) (barV z)))) = _
    rw [hb.1, hb.2, map_zero, hv']

/-- Smoothness of a real tangent endomorphism in the adapted
coordinates of the tangent bundle. -/
def SmoothEnd (K : EndField G) : Prop :=
  ∀ c : Coord G, ∃ g : (B × V) × (B × V) → B × V,
    ContDiffOn ℝ ∞ g (c.total.target ×ˢ Set.univ) ∧
    ∀ (x : X) (_ : x ∈ c.total.source) (t : RealT B V x),
      (baseD c.base (f x) (proj G x (K x t)), fiberD c.total x (K x t)) =
        g (c.total x, (baseD c.base (f x) (proj G x t), fiberD c.total x t))

/-- In adapted real tangent coordinates the relative component of K
is i times the difference between the input vertical component and
twice the Dolbeault coefficient. This gives smoothness directly. -/
lemma smooth_induced [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V]
    [SMulCommClass ℝ ℂ B] [SMulCommClass ℝ ℂ V]
    (q : Lift01 G) (hq : IsLift01 G q) (K : EndField G)
    (hK : ∀ x, InducedBy (proj G x) (G.J x) (G.square x) (q x) (K x)) :
    SmoothEnd G K := by
  intro c
  obtain ⟨g,hg,he⟩ := hq.2.1 c
  let U : Set ((B × V) × (B × V)) := c.total.target ×ˢ Set.univ
  let H : (B × V) × (B × V) → V := fun z => g (z.1,z.2.1)
  have hH : ContDiffOn ℝ ∞ H U :=
    hg.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
      (fun z hz => ⟨hz.1,trivial⟩)
  have hI : ContDiffOn ℝ ∞ (fun _ : (B × V) × (B × V) => Complex.I) U :=
    contDiff_const.contDiffOn
  have hu : ContDiffOn ℝ ∞ (fun z : (B × V) × (B × V) => z.2.1) U :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have hv : ContDiffOn ℝ ∞ (fun z : (B × V) × (B × V) => z.2.2) U :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  refine ⟨fun z => (Complex.I • z.2.1, Complex.I • (z.2.2 - (H z + H z))),
    (hI.smul hu).prodMk (hI.smul (hv.sub (hH.add hH))), ?_⟩
  intro x hx t
  have hw : vec t (K x t) ∈ preimage01 (vertical01 G x) (q x) :=
    ((hK x).2.2.2 _).mpr rfl
  have hm := canonical_representative (proj G x) (G.J x) (G.square x)
    (q x) (hq.1 x) (vec t (K x t)) hw
  have hc := read_same (proj G x) (G.J x) (G.square x) (fiberD c.total x)
    (c.fiber_holomorphic x hx) (vec t (K x t)) (q x (toConj (proj G x t))) hm
  have hc' := hc.trans (he x hx (proj G x t))
  apply Prod.ext
  · change baseD c.base (f x) (proj G x (K x t)) =
      Complex.I • baseD c.base (f x) (proj G x t)
    rw [(hK x).2.1 t, map_smul]
  · have h := recover_imaginary (fiberD c.total x) (vec t (K x t))
    rw [hc'] at h
    exact h

/-- Li–Sheng, Lemma 2.14. On a smooth locally trivial bundle with
integrable relative complex structure the two prescribed lifts
determine a global smooth (1,0)-connection with the stated local
expression. The induced Dolbeault operator is quotientLift of q.
Its inverse-image subbundle is the negative-i eigenspace of the
constructed smooth almost complex structure K. The last two
conditions express purity by conjugate subbundle membership and
by the positive-i eigenvector equation respectively. -/
theorem lemma214_inducedPureConnection
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℝ, B × V) ∞ X] [IsManifold 𝓘(ℂ, B) ∞ S]
    [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V]
    [SMulCommClass ℝ ℂ B] [SMulCommClass ℝ ℂ V]
    (p : Lift10 G) (q : Lift01 G) (hp : IsLift10 G p) (hq : IsLift01 G q) :
    ∃ (r : Lift10 G) (K : EndField G),
      IsLift10 G r ∧ LocalFormula G p q r ∧ SmoothDolbeault G q ∧
      SmoothEnd G K ∧
      (∀ x, InducedBy (proj G x) (G.J x) (G.square x) (q x) (K x)) ∧
      (∀ (x : X) (z : CVec (RealT B V x)),
        z ∈ vertical01 G x ↔ cMap (proj G x) z = 0 ∧ vi z = K x (vr z)) ∧
      ∀ (x : X) (b : B),
        (vertical01 G x).mkQ (r x b) = (vertical01 G x).mkQ (p x b) ∧
        (vertical01 G x).mkQ (barV (r x b)) =
          quotientLift (vertical01 G x) (q x) (toConj b) ∧
        barV (r x b) ∈ preimage01 (vertical01 G x) (q x) ∧
        vi (r x b) = -(K x (vr (r x b))) := by
  have ex (x : X) := assemble_linear (proj G x) (G.J x) (G.square x)
    (p x) (q x) (hp.1 x) (hq.1 x)
  let r : Lift10 G := fun x => Classical.choose (ex x)
  have hm : Assembled G p q r := fun x => Classical.choose_spec (ex x)
  have hr := assembled_is_lift G p q r hp hq hm
  have ek (x : X) := induced_exists (proj G x) (G.J x) (G.square x)
    (q x) (hq.1 x)
  let K : EndField G := fun x => Classical.choose (ek x)
  have hK : ∀ x, InducedBy (proj G x) (G.J x) (G.square x) (q x) (K x) :=
    fun x => Classical.choose_spec (ek x)
  refine ⟨r,K,hr,assembled_formula G p q r hr hm,smooth_quotient G q hq,
    smooth_induced G q hq K hK,hK,?_,?_⟩
  · intro x z
    exact vertical_characterization (proj G x) (G.J x) (G.square x)
      (q x) (hq.1 x) (K x) (hK x) z
  · intro x b
    have h := hm x b
    have pure : barV (r x b) ∈ preimage01 (vertical01 G x) (q x) :=
      (mem_preimage01 _ _ _).mpr ⟨b,h.2⟩
    refine ⟨(quotient_eq_iff _ _ _).mpr h.1,
      (quotient_eq_iff (vertical01 G x) (barV (r x b)) (q x (toConj b))).mpr h.2,
      pure, ?_⟩
    have he := ((hK x).2.2.2 _).mp pure
    change -(vi (r x b)) = K x (vr (r x b)) at he
    rw [← he, neg_neg]

end Geometry
end NzLean.DifferentialGeometry.Bundle214
end
