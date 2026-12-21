import NonlinearBKNMorphism.Geometry.FlatBundles.ClosedOrbitIncidence
import NonlinearBKNMorphism.Geometry.FlatBundles.ProjectiveHolomorphicGraphClosed
import NonlinearBKNMorphism.Geometry.FlatBundles.JointMonodromyRadical
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
Proposition 5.23(ii), equivariance at a fixed point of the reference fiber.

The main theorem concerns actual algebraic actions on the product
over Spec ℂ. A separate specialization in matrix coordinates below
addresses the paired monodromy of Definition 5.20.
-/

noncomputable section
open Set
open scoped Manifold
namespace ComplexFiberBundle.Geometry.FlatBundles.Equivariance

open AffineCoordinates LinearSlice.Chow
open NzLean.NonlinearHarmonicMetrics.Definition520

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {A B I J K L : Type} {X Y : Type*}

/-- A map on an affine chart with coordinates a, expressed in the
homogeneous coordinates r of a quasi-projective target. The principal
opens cover the chart. The scalar can vary with the point. -/
def LocalCoordinates (a : A → K → ℂ) (r : A → I → ℂ) : Prop :=
  ∀ x : A, ∃ (s : A → ℂ) (p : A → I → ℂ),
    IsPoly a s ∧ s x ≠ 0 ∧ (∀ i, IsPoly a (fun z => p z i)) ∧
    ∀ z, s z ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ p z = c • r z

/-- Point separation in projective coordinates. -/
def Separates (v : Y → J → ℂ) : Prop :=
  (∀ y, v y ≠ 0) ∧ ∀ y y' (c : ℂ), v y = c • v y' → y = y'

/-- Regularity of a morphism of quasi-projective varieties, in
homogeneous coordinates. On a neighborhood of each point the target
coordinates are polynomials of a common degree in the source coordinates.
Different neighborhoods may use different polynomials and degrees. -/
def Regular (u : X → I → ℂ) (v : Y → J → ℂ) (ψ : X → Y) : Prop :=
  ∀ x : X, ∃ (k n : ℕ) (s : MvPolynomial I ℂ) (p : J → MvPolynomial I ℂ),
    s.IsHomogeneous k ∧ MvPolynomial.eval (u x) s ≠ 0 ∧
    (∀ j, (p j).IsHomogeneous n) ∧
    ∀ z, MvPolynomial.eval (u z) s ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧
      (fun j => MvPolynomial.eval (u z) (p j)) = c • v (ψ z)

variable {a : A → K → ℂ} {b : B → L → ℂ}
    {u : X → I → ℂ} {v : Y → J → ℂ} {ψ : X → Y}
    {r : A → X} {t : B → Y}

lemma LocalCoordinates.precompose {s : A → I → ℂ}
    (h : LocalCoordinates a s) {f : B → A} (hf : PolyMap b a f) :
    LocalCoordinates b (s ∘ f) := by
  intro x
  obtain ⟨d,p,hd,hx,hp,he⟩ := h (f x)
  exact ⟨d ∘ f,p ∘ f,hd.comp hf,hx,fun i => (hp i).comp hf,
    fun z hz => he (f z) hz⟩

lemma Regular.compose (h : Regular u v ψ) (hr : LocalCoordinates a (u ∘ r)) :
    LocalCoordinates a (v ∘ ψ ∘ r) := by
  intro x
  obtain ⟨d,q,hd,hx,hq,he⟩ := hr x
  obtain ⟨k,n,s,p,hs,hsx,hp,hh⟩ := h (r x)
  let f : A → ℂ := fun z => MvPolynomial.eval (q z) s
  refine ⟨fun z => d z * f z,fun z j => MvPolynomial.eval (q z) (p j),
    hd.mul (poly_eval hq s),?_,fun j => poly_eval hq _,?_⟩
  · obtain ⟨c,hc,hc'⟩ := he x hx
    apply mul_ne_zero hx
    rw [show f x = MvPolynomial.eval (q x) s from rfl,hc',hs.eval_smul]
    exact mul_ne_zero (pow_ne_zero _ hc) hsx
  intro z hz
  obtain ⟨c,hc,hc'⟩ := he z (left_ne_zero_of_mul hz)
  have hs' : MvPolynomial.eval (u (r z)) s ≠ 0 := by
    have hu : MvPolynomial.eval (q z) s ≠ 0 := right_ne_zero_of_mul hz
    rw [hc',hs.eval_smul] at hu
    exact right_ne_zero_of_mul hu
  obtain ⟨e,he',hpe⟩ := hh (r z) hs'
  refine ⟨c^n * e,mul_ne_zero (pow_ne_zero _ hc) he',?_⟩
  funext j
  simp only [hc',(hp j).eval_smul,Function.comp_apply,Pi.smul_apply,smul_eq_mul]
  have ht : MvPolynomial.eval (u (r z)) (p j) = e * v (ψ (r z)) j := congrFun hpe j
  rw [ht,mul_assoc]

private lemma fst_map (a : A → K → ℂ) (b : B → L → ℂ) :
    PolyMap (pairCoords a b) a Prod.fst :=
  fun i => poly_var _ (Sum.inl i)

private lemma snd_map (a : A → K → ℂ) (b : B → L → ℂ) :
    PolyMap (pairCoords a b) b Prod.snd :=
  fun i => poly_var _ (Sum.inr i)

/-- On a principal open, multiply by its defining equation to extend
a polynomial test from that open to the entire closure. -/
private lemma local_test {s : A → ℂ} {D : Set A} {x : A}
    (hx : x ∈ zar a D) (hs : IsPoly a s) (h : s x ≠ 0) {f : A → ℂ}
    (hf : IsPoly a f) (hz : ∀ y ∈ D, s y ≠ 0 → f y = 0) : f x = 0 := by
  have hm : s x * f x = 0 := by
    apply (hs.mul hf).zero_on _ hx
    intro y hy
    by_cases hb : s y = 0
    · exact mul_eq_zero.mpr (.inl hb)
    · exact mul_eq_zero.mpr (.inr (hz y hy hb))
  exact (mul_eq_zero.mp hm).resolve_left h

private lemma diagonal {g h : A → Y} (hv : Separates v)
    (hg : LocalCoordinates a (v ∘ g)) (hh : LocalCoordinates a (v ∘ h)) :
    zar a {z | g z = h z} = {z | g z = h z} := by
  refine Set.Subset.antisymm ?_ (subset_zar _ _)
  intro x hx
  obtain ⟨s,p,hs,hsx,hp,he⟩ := hg x
  obtain ⟨t,q,ht,htx,hq,he'⟩ := hh x
  have hdet (i j : J) : p x i * q x j - p x j * q x i = 0 := by
    apply local_test hx (hs.mul ht) (mul_ne_zero hsx htx)
      (((hp i).mul (hq j)).sub ((hp j).mul (hq i)))
    intro y hy hd
    change g y = h y at hy
    obtain ⟨c,_,hc⟩ := he y (left_ne_zero_of_mul hd)
    obtain ⟨e,_,he''⟩ := he' y (right_ne_zero_of_mul hd)
    simp only [hc,he'',Function.comp_apply,hy,Pi.smul_apply,smul_eq_mul]
    ring
  obtain ⟨c,hc,hpx⟩ := he x hsx
  obtain ⟨e,he,hqx⟩ := he' x htx
  obtain ⟨j,hj⟩ : ∃ j, v (h x) j ≠ 0 := by
    by_contra! hn
    exact hv.1 _ (funext hn)
  apply hv.2 _ _ (v (g x) j / v (h x) j)
  funext i
  have hd := sub_eq_zero.mp (hdet i j)
  simp only [hpx,hqx,Function.comp_apply,Pi.smul_apply,smul_eq_mul] at hd
  change v (g x) i = _ * _
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hj).mpr
  apply mul_left_cancel₀ (mul_ne_zero hc he)
  calc
    _ = (c * v (g x) i) * (e * v (h x) j) := by ring
    _ = (c * v (g x) j) * (e * v (h x) i) := hd
    _ = _ := by ring

/-- Pull back the Segre equations of a closed set of the projective
product. This tests the product coordinates jointly. -/
theorem pull_segre {u' : X → V I} {v' : Y → V J} {S : Set (X × Y)}
    (hS : ProjectiveProductClosed u' v' S)
    (hr : LocalCoordinates a (fun z => (u' (r z)).ofLp))
    (ht : LocalCoordinates b (fun z => (v' (t z)).ofLp)) :
    zar (pairCoords a b) {z | (r z.1,t z.2) ∈ S} = {z | (r z.1,t z.2) ∈ S} := by
  refine Set.Subset.antisymm ?_ (subset_zar _ _)
  intro x hx
  obtain ⟨E,hE,hZ⟩ := hS
  apply (hZ _).mpr
  intro f hf
  obtain ⟨n,hn⟩ := hE f hf
  obtain ⟨s,p,hs,hsx,hp,he⟩ := hr.precompose (fst_map a b) x
  obtain ⟨u,q,hu,hux,hq,he'⟩ := ht.precompose (snd_map a b) x
  let P := fun z (ij : I × J) => p z ij.1 * q z ij.2
  let w := fun z : A × B => (r z.1,t z.2)
  let C := fun z (ij : I × J) => u' (w z).1 ij.1 * v' (w z).2 ij.2
  have hm (z) (hz : s z * u z ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ P z = c • C z := by
    obtain ⟨c,hc,he₁⟩ := he z (left_ne_zero_of_mul hz)
    obtain ⟨e,he₂,he₃⟩ := he' z (right_ne_zero_of_mul hz)
    refine ⟨c*e,mul_ne_zero hc he₂,?_⟩
    funext ij
    simp only [P,he₁,he₃,C,w,Function.comp_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hpq (ij : I × J) : IsPoly (pairCoords a b) (fun z => P z ij) :=
    (hp _).mul (hq _)
  have hx' : MvPolynomial.eval (P x) f = 0 := by
    apply local_test hx (hs.mul hu) (mul_ne_zero hsx hux) (poly_eval hpq f)
    intro z hz h
    obtain ⟨c,_,hp'⟩ := hm z h
    rw [hp',hn.eval_smul,show MvPolynomial.eval (C z) f = 0 from
      (hZ (w z)).mp hz f hf,mul_zero]
  obtain ⟨c,hc,hp'⟩ := hm x (mul_ne_zero hsx hux)
  rw [hp',hn.eval_smul] at hx'
  exact (mul_eq_zero.mp hx').resolve_left (pow_ne_zero _ hc)

variable [Fintype I] [Fintype J] [TopologicalSpace X] [TopologicalSpace Y]

/-- The projective branch uses homogeneous embeddings of the underlying
complex manifolds. The source is compact, as for a projective variety.
The argument never needs compactness of the target. -/
def ProjectiveCase (u : X → V I) (v : Y → V J) (ψ : X → Y) : Prop :=
  ∃ (d m : ℕ) (_ : ChartedSpace (Domain d) X) (_ : ChartedSpace (Domain m) Y),
    CompactSpace X ∧ IsManifold 𝓘(ℂ,Domain d) 1 X ∧
    ProjectiveEmbedding d u ∧ ProjectiveEmbedding m v ∧ Holomorphic d m ψ

/-- The two alternatives in Proposition 5.23(ii). In the algebraic
case it suffices that the target is separated by its coordinates. -/
def Alternatives (u : X → V I) (v : Y → V J) (ψ : X → Y) : Prop :=
  (Separates (fun y => (v y).ofLp) ∧
    Regular (fun x => (u x).ofLp) (fun y => (v y).ofLp) ψ) ∨
    ProjectiveCase u v ψ

variable {u' : X → V I} {v' : Y → V J}

/-- The result on arbitrary affine charts of the acting groups,
with their two algebraic orbit maps. The charts may be the full groups. -/
theorem closed_chart (h : Alternatives u' v' ψ)
    (hr : LocalCoordinates a (fun z => (u' (r z)).ofLp))
    (ht : LocalCoordinates b (fun z => (v' (t z)).ofLp)) :
    zar (pairCoords a b) {z | ψ (r z.1) = t z.2} = {z | ψ (r z.1) = t z.2} := by
  rcases h with ⟨hv,hψ⟩|⟨d,m,c₁,c₂,hc,hM,h₁,h₂,hψ⟩
  · have hp := hψ.compose (r := r) hr
    exact diagonal (g := fun z : A × B => ψ (r z.1)) (h := fun z : A × B => t z.2)
      hv (hp.precompose (fst_map a b)) (ht.precompose (snd_map a b))
  · exact pull_segre (r := r) (t := t)
      (projectiveHolomorphicGraphClosed h₁ h₂ hψ) hr ht

section ProductScheme
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits OrbitIncidence
variable {P Q G H : ComplexScheme} {M N : Type}
    {u : ComplexPoint P → V M} {v : ComplexPoint Q → V N}

/-- The scheme point of a complex point and the evaluation of regular
functions at it, using the given structure morphism to Spec ℂ. -/
def underlying (x : ComplexPoint P) : P.left := x.left (IsLocalRing.closedPoint ℂ)

lemma point_le (x : ComplexPoint P) {U : P.left.Opens} (h : underlying x ∈ U) :
    (⊤ : baseScheme.Opens) ≤ x.left ⁻¹ᵁ U := by
  intro z _
  have ez : z = (IsLocalRing.closedPoint ℂ : PrimeSpectrum ℂ) :=
    @Subsingleton.elim (PrimeSpectrum ℂ) inferInstance _ _
  rw [ez]
  exact h

def valueAt (x : ComplexPoint P) {U : P.left.Opens} (h : underlying x ∈ U) :
    Γ(P.left,U) →+* ℂ :=
  (x.left.appLE U ⊤ (point_le x h) ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom

def scalarSections (P : ComplexScheme) (U : P.left.Opens) : ℂ →+* Γ(P.left,U) :=
  ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ P.hom.appLE ⊤ U (by simp)).hom

lemma valueAt_pull (f : P ⟶ Q) {U : Q.left.Opens} {V : P.left.Opens}
    (e : V ≤ f.left ⁻¹ᵁ U) (a : Γ(Q.left,U)) (x : ComplexPoint P)
    (hx : underlying x ∈ V) :
    valueAt x hx (f.left.appLE U V e a) =
      valueAt (x ≫ f) (U := U) (e hx) a := by
  change ((x.left.appLE V ⊤ _ ≫ (Scheme.ΓSpecIso (.of ℂ)).hom)
    (f.left.appLE U V e a)) = ((x.left ≫ f.left).appLE U ⊤ _ ≫
      (Scheme.ΓSpecIso (.of ℂ)).hom) a
  rw [← CommRingCat.comp_apply,← Category.assoc,Scheme.Hom.appLE_comp_appLE]

lemma valueAt_constants (x : ComplexPoint P) {U : P.left.Opens}
    (h : underlying x ∈ U) (a : ℂ) : valueAt x h (scalarSections P U a) = a := by
  change (x.left.appLE U ⊤ _ ≫ (Scheme.ΓSpecIso (.of ℂ)).hom)
    (((Scheme.ΓSpecIso (.of ℂ)).inv ≫ P.hom.appLE ⊤ U _) a) = a
  erw [← CommRingCat.comp_apply,Category.assoc,← Category.assoc (P.hom.appLE _ _ _),
    Scheme.Hom.appLE_comp_appLE]
  have w : x.left ≫ P.hom = 𝟙 baseScheme := Over.w x
  have he : (x.left ≫ P.hom).appLE ⊤ ⊤ (by simp) =
      𝟙 (Γ(baseScheme,⊤)) := by
    apply (congrArg (fun f : baseScheme ⟶ baseScheme => f.appLE ⊤ ⊤ (by simp)) w).trans
    simp [Scheme.Hom.appLE]
  erw [he,Category.id_comp,Iso.inv_hom_id]
  rfl

lemma valueAt_nonzero (x : ComplexPoint P) {U : P.left.Opens}
    (h : underlying x ∈ U) (a : Γ(P.left,U)) :
    underlying x ∈ P.left.basicOpen a ↔ valueAt x h a ≠ 0 := by
  have he : x.left ⁻¹ᵁ U = ⊤ := top_unique (point_le x h)
  let i := (homOfLE (point_le x h)).op
  let _ : IsIso i := by
    have hh : homOfLE (point_le x h) = eqToHom he.symm := Subsingleton.elim _ _
    unfold i
    rw [hh]
    infer_instance
  change (IsLocalRing.closedPoint ℂ) ∈ x.left ⁻¹ᵁ P.left.basicOpen a ↔ _
  rw [Scheme.preimage_basicOpen,← Scheme.basicOpen_res_eq _ _ i]
  have eq := basicOpen_eq_of_affine' (R := .of ℂ) (x.left.appLE U ⊤ (point_le x h) a)
  change (IsLocalRing.closedPoint ℂ) ∈ baseScheme.basicOpen
    (x.left.appLE U ⊤ (point_le x h) a) ↔ _
  rw [eq]
  change (IsLocalRing.closedPoint ℂ) ∈ PrimeSpectrum.basicOpen (valueAt x h a) ↔ _
  rw [PrimeSpectrum.mem_basicOpen]
  change valueAt x h a ∉ IsLocalRing.maximalIdeal ℂ ↔ _
  rw [IsLocalRing.maximalIdeal_eq_bot,Ideal.mem_bot]

lemma valueAt_poly (x : ComplexPoint P) {U : P.left.Opens}
    (h : underlying x ∈ U) (s : M → Γ(P.left,U)) (f : MvPolynomial M ℂ) :
    valueAt x h (MvPolynomial.eval₂Hom (scalarSections P U) s f) =
      MvPolynomial.eval (fun i => valueAt x h (s i)) f := by
  suffices (valueAt x h).comp (MvPolynomial.eval₂Hom (scalarSections P U) s) =
      MvPolynomial.eval (fun i => valueAt x h (s i)) by
    exact DFunLike.congr_fun this f
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply,MvPolynomial.eval₂Hom_C,MvPolynomial.eval_C,valueAt_constants]
  · intro i
    simp

/-- Homogeneous coordinates of a closed projective embedding. The
open U i is the part where the i-th coordinate does not vanish. It
is affine, and all its regular functions are polynomials over ℂ in the
ratios s i j. These are the closed immersion conditions on the standard
affine charts. The transition equations are identities of sections. -/
structure ProjectiveCoordinates (P : ComplexScheme) (u : ComplexPoint P → V M) where
  U : M → P.left.Opens
  s : ∀ i, M → Γ(P.left,U i)
  cover : (⨆ i, U i) = ⊤
  affine : ∀ i, IsAffineOpen (U i)
  generate : ∀ i, Function.Surjective (MvPolynomial.eval₂Hom (scalarSections P (U i)) (s i))
  unit : ∀ i, s i i = 1
  overlap : ∀ i j, P.left.basicOpen (s i j) = U i ⊓ U j
  cocycle : ∀ (i j k : M) (W : P.left.Opens) (hi : W ≤ U i) (hj : W ≤ U j),
    P.left.presheaf.map (homOfLE hi).op (s i k) =
      P.left.presheaf.map (homOfLE hi).op (s i j) *
      P.left.presheaf.map (homOfLE hj).op (s j k)
  domain : ∀ i x, underlying x ∈ U i ↔ u x i ≠ 0
  ratio : ∀ i j x (h : underlying x ∈ U i),
    valueAt x h (s i j) = (u x i)⁻¹ * u x j

/-- A pair of the given projective embeddings has regular Segre
coordinates on the specified product scheme. Pull the two tuples back
to a common open of the product. No regularity of the map whose graph
is being tested is assumed. -/
theorem product_sections (hu : ProjectiveCoordinates P u) (hv : ProjectiveCoordinates Q v)
    (p : ComplexPoint P × ComplexPoint Q) :
    ∃ (W : (P ⨯ Q).left.Opens) (s : M × N → Γ((P ⨯ Q).left,W)),
      pairPoint p ∈ W ∧
      ∀ (q : ComplexPoint P × ComplexPoint Q) (hq : underlying (prod.lift q.1 q.2) ∈ W),
        ∃ c : ℂ, c ≠ 0 ∧
          (fun ij => valueAt (prod.lift q.1 q.2) hq (s ij)) =
            c • (fun ij : M × N => u q.1 ij.1 * v q.2 ij.2) := by
  have all₁ : underlying p.1 ∈ ⨆ i, hu.U i := hu.cover.symm ▸
    (show underlying p.1 ∈ (⊤ : P.left.Opens) from trivial)
  have all₂ : underlying p.2 ∈ ⨆ j, hv.U j := hv.cover.symm ▸
    (show underlying p.2 ∈ (⊤ : Q.left.Opens) from trivial)
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp all₁
  obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp all₂
  let π : P ⨯ Q ⟶ P := prod.fst
  let ρ : P ⨯ Q ⟶ Q := prod.snd
  let W := (π.left ⁻¹ᵁ hu.U i) ⊓ (ρ.left ⁻¹ᵁ hv.U j)
  let a := π.left.appLE (hu.U i) W inf_le_left
  let b := ρ.left.appLE (hv.U j) W inf_le_right
  let S := fun ij : M × N => a (hu.s i ij.1) * b (hv.s j ij.2)
  refine ⟨W,S,?_,?_⟩
  · change underlying (prod.lift p.1 p.2 ≫ π) ∈ hu.U i ∧
      underlying (prod.lift p.1 p.2 ≫ ρ) ∈ hv.U j
    simp only [π,ρ,prod.lift_fst,prod.lift_snd]
    exact ⟨hi,hj⟩
  intro q hq
  have hqa : underlying (prod.lift q.1 q.2 ≫ π) ∈ hu.U i := hq.1
  have hqb : underlying (prod.lift q.1 q.2 ≫ ρ) ∈ hv.U j := hq.2
  have ha := (hu.domain i _).mp hqa
  have hb := (hv.domain j _).mp hqb
  simp only [π,ρ,prod.lift_fst,prod.lift_snd] at ha hb
  refine ⟨(u q.1 i)⁻¹ * (v q.2 j)⁻¹,mul_ne_zero (inv_ne_zero ha) (inv_ne_zero hb),?_⟩
  funext ij
  dsimp only [S,a,b]
  have h1 := (valueAt_pull π (U := hu.U i) (V := W) inf_le_left
    (hu.s i ij.1) (prod.lift q.1 q.2) hq).trans (hu.ratio i ij.1 _ hqa)
  have h2 := (valueAt_pull ρ (U := hv.U j) (V := W) inf_le_right
    (hv.s j ij.2) (prod.lift q.1 q.2) hq).trans (hv.ratio j ij.2 _ hqb)
  rw [map_mul,h1,h2]
  simp only [π,ρ,prod.lift_fst,prod.lift_snd,Pi.smul_apply,smul_eq_mul]
  ring

theorem projectiveProduct_closed (hu : ProjectiveCoordinates P u)
    (hv : ProjectiveCoordinates Q v)
    {C : Set (ComplexPoint P × ComplexPoint Q)} (h : ProjectiveProductClosed u v C) :
    ZariskiClosedPairs C := by
  obtain ⟨E,hE,hC⟩ := h
  refine ⟨closure (pairPoint '' C),isClosed_closure,Set.ext fun p => ⟨?_,?_⟩⟩
  · intro hp
    exact subset_closure ⟨p,hp,rfl⟩
  intro hp
  rw [hC]
  intro f hf
  obtain ⟨d,hd⟩ := hE f hf
  obtain ⟨W,s,hpW,hs⟩ := product_sections hu hv p
  let F := MvPolynomial.eval₂Hom (scalarSections (P ⨯ Q) W) s f
  let D := (P ⨯ Q).left.basicOpen F
  have test (q : ComplexPoint P × ComplexPoint Q) (hq : underlying (prod.lift q.1 q.2) ∈ W) :
      pairPoint q ∈ D ↔
        MvPolynomial.eval (fun ij : M × N => u q.1 ij.1 * v q.2 ij.2) f ≠ 0 := by
    obtain ⟨c,hc,he⟩ := hs q hq
    refine (valueAt_nonzero (prod.lift q.1 q.2) hq F).trans ?_
    unfold F
    rw [valueAt_poly,he,hd.eval_smul]
    exact ⟨right_ne_zero_of_mul,mul_ne_zero (pow_ne_zero _ hc)⟩
  by_contra hn
  obtain ⟨_,hD,q,hq,rfl⟩ :=
    mem_closure_iff.mp hp _ D.isOpen ((test p hpW).mpr hn)
  exact (test q ((P ⨯ Q).left.basicOpen_le F hD)).mp hD ((hC q).mp hq f hf)

open Filter
open scoped Topology

/-- Analytification in projective coordinates. The coordinates used to
describe the analytic submanifold are the ratios of the regular
sections of the **same** scheme. On every affine piece its topology is
the subspace topology, and local coordinates are restrictions of
ambient holomorphic maps. -/
def analyticRatios [Fintype M] (u : ComplexPoint P → V M) (i : M) (x : ComplexPoint P) : V M :=
  (u x i)⁻¹ • u x

/-- Both the topological and analytic structures come from the
closed affine embeddings furnished by the algebraic coordinates. -/
structure Analytification (P : ComplexScheme) (u : ComplexPoint P → V M) (d : ℕ)
    [Fintype M] [TopologicalSpace (ComplexPoint P)]
    [ChartedSpace (Domain d) (ComplexPoint P)] where
  proper : AlgebraicGeometry.IsProper P.hom
  coords : ProjectiveCoordinates P u
  hausdorff : T2Space (ComplexPoint P)
  compact : CompactSpace (ComplexPoint P)
  manifold : IsManifold 𝓘(ℂ,Domain d) 1 (ComplexPoint P)
  embedding : ProjectiveEmbedding d u
  opens : ∀ i, IsOpen {x | underlying x ∈ coords.U i}
  induced : ∀ i, Topology.IsEmbedding
    (fun x : {x | underlying x ∈ coords.U i} => analyticRatios u i x.val)
  inverseChart : ∀ i x, underlying x ∈ coords.U i →
    ∃ F : V M → Domain d, AnalyticAt ℂ F (analyticRatios u i x) ∧
      ∀ᶠ y in 𝓝 x, chartAt (Domain d) x y = F (analyticRatios u i y)


section ChartCriterion

variable [Fintype M] [Fintype N] {d m : ℕ}
    [TopologicalSpace (ComplexPoint P)] [TopologicalSpace (ComplexPoint Q)]
    [ChartedSpace (Domain d) (ComplexPoint P)] [ChartedSpace (Domain m) (ComplexPoint Q)]

lemma analyticRatios_chart (X : Analytification P u d) (x : ComplexPoint P)
    (i : M) (hx : underlying x ∈ X.coords.U i) :
    AnalyticAt ℂ (analyticRatios u i ∘ (chartAt (Domain d) x).symm)
      (chartAt (Domain d) x x) :=
  X.embedding.analytic x (EuclideanSpace.proj i) ((X.coords.domain i x).mp hx)

/-- Holomorphicity on the analytifications, expressed in affine
coordinates of the given algebraic varieties. At each point, each
normalized tuple in the target extends holomorphically off the
embedded source on the corresponding affine chart. -/
def AnalyticOnVarieties (X : Analytification P u d) (Y : Analytification Q v m)
    (φ : ComplexPoint P → ComplexPoint Q) : Prop :=
  Continuous φ ∧ ∀ x i j, underlying x ∈ X.coords.U i →
    underlying (φ x) ∈ Y.coords.U j →
    ∃ F : V M → V N, AnalyticAt ℂ F (analyticRatios u i x) ∧
      ∀ᶠ y in 𝓝 x, analyticRatios v j (φ y) = F (analyticRatios u i y)

theorem analyticOnVarieties_iff (X : Analytification P u d) (Y : Analytification Q v m)
    (φ : ComplexPoint P → ComplexPoint Q) :
    AnalyticOnVarieties X Y φ ↔ Holomorphic d m φ := by
  let cx := chartAt (Domain d) (M := ComplexPoint P)
  let cy := chartAt (Domain m) (M := ComplexPoint Q)
  constructor
  · rintro ⟨hc,hφ⟩
    refine ⟨hc,?_⟩
    intro x
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show underlying x ∈ ⨆ i, X.coords.U i by rw [X.coords.cover]; trivial)
    obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show underlying (φ x) ∈ ⨆ j, Y.coords.U j by rw [Y.coords.cover]; trivial)
    obtain ⟨F,hF,eF⟩ := hφ x i j hi hj
    obtain ⟨g,hg,eg⟩ := Y.inverseChart j (φ x) hj
    have hg' : AnalyticAt ℂ (g ∘ F) (analyticRatios u i x) := by
      rw [eF.self_of_nhds] at hg
      exact hg.comp hF
    have ha := analyticRatios_chart X x i hi
    have hx : x ∈ (cx x).source := mem_chart_source _ _
    have ha' : AnalyticAt ℂ ((g ∘ F) ∘ (analyticRatios u i ∘ (cx x).symm)) (cx x x) := by
      apply AnalyticAt.comp _ ha
      change AnalyticAt ℂ (g ∘ F) (analyticRatios u i ((cx x).symm (cx x x)))
      rwa [(cx x).left_inv hx]
    apply ha'.congr
    have ht : Tendsto (cx x).symm (𝓝 (cx x x)) (𝓝 x) := by
      simpa only [(cx x).left_inv hx] using
        ((cx x).continuousAt_symm ((cx x).map_source hx)).tendsto
    filter_upwards [ht.eventually eF,(hc.continuousAt.tendsto.comp ht).eventually eg]
      with z hz hgz
    change g (F (analyticRatios u i ((cx x).symm z))) = _
    rw [← hz]
    exact hgz.symm
  rintro ⟨hc,hφ⟩
  refine ⟨hc,?_⟩
  intro x i j hi hj
  obtain ⟨g,hg,eg⟩ := X.inverseChart i x hi
  have hx : x ∈ (cx x).source := mem_chart_source _ _
  have hy : φ x ∈ (cy (φ x)).source := mem_chart_source _ _
  let H := cy (φ x) ∘ φ ∘ (cx x).symm
  let K := analyticRatios v j ∘ (cy (φ x)).symm
  have hH : AnalyticAt ℂ H (cx x x) := hφ x
  have hK : AnalyticAt ℂ K (H (cx x x)) := by
    simp only [H,Function.comp_apply,(cx x).left_inv hx]
    exact analyticRatios_chart Y (φ x) j hj
  refine ⟨(K ∘ H) ∘ g,?_,?_⟩
  · apply AnalyticAt.comp _ hg
    rw [← eg.self_of_nhds]
    exact hK.comp hH
  filter_upwards [eg,(cx x).open_source.mem_nhds hx,
    hc.continuousAt.tendsto.eventually ((cy (φ x)).open_source.mem_nhds hy)]
    with y hey hxy hyy
  change cx x y = g (analyticRatios u i y) at hey
  simp only [Function.comp_apply,H,K,← hey,(cx x).left_inv hxy,(cy (φ x)).left_inv hyy]

end ChartCriterion

/-- The graph of an algebraic morphism is closed because its target
is separated. The equalizer is taken in schemes over Spec ℂ. For the
converse direction, pull its closed immersion back to the source of
a complex point. A surjective closed immersion into Spec ℂ is an
isomorphism, since the source of the point is reduced. -/
theorem algebraicGraph (f : P ⟶ Q) [AlgebraicGeometry.IsSeparated Q.hom] :
    ZariskiClosedPairs {p : ComplexPoint P × ComplexPoint Q | p.1 ≫ f = p.2} := by
  let r : P ⨯ Q ⟶ Q := prod.fst ≫ f
  let t : P ⨯ Q ⟶ Q := prod.snd
  let i := equalizer.ι r t
  have hi : IsClosedImmersion i.left := by unfold i; infer_instance
  refine ⟨Set.range i.left,(Scheme.Hom.isClosedEmbedding i.left).isClosed_range,?_⟩
  ext p
  let x : ComplexPoint (P ⨯ Q) := prod.lift p.1 p.2
  change p.1 ≫ f = p.2 ↔ x.left (IsLocalRing.closedPoint ℂ) ∈ Set.range i.left
  have e : x ≫ r = x ≫ t ↔ p.1 ≫ f = p.2 := by simp [x,r,t]
  rw [← e]
  constructor
  · intro h
    refine ⟨(equalizer.lift x h).left (IsLocalRing.closedPoint ℂ),?_⟩
    exact congrArg (fun g : ComplexPoint (P ⨯ Q) => g.left (IsLocalRing.closedPoint ℂ))
      (show equalizer.lift x h ≫ i = x from equalizer.lift_ι x h)
  intro hp
  have hs : AlgebraicGeometry.Surjective (pullback.fst x.left i.left) := by
    constructor
    intro z
    rw [← Set.mem_range,Scheme.Pullback.range_fst]
    have ez : z = (IsLocalRing.closedPoint ℂ : PrimeSpectrum ℂ) := @Subsingleton.elim (PrimeSpectrum ℂ) inferInstance _ _
    rw [ez]
    exact hp
  have hi' := isIso_of_isClosedImmersion_of_surjective (Y := baseScheme)
    (pullback.fst x.left i.left)
  apply (Over.forget baseScheme).map_injective
  change x.left ≫ r.left = x.left ≫ t.left
  rw [← cancel_epi (pullback.fst x.left i.left),← Category.assoc,← Category.assoc,
    pullback.condition,Category.assoc,Category.assoc,← Over.comp_left,← Over.comp_left,
    show i ≫ r = i ≫ t from equalizer.condition r t]


/-- The projective case uses two analytified projective varieties over
the very schemes supporting the two actions. Every affine coordinate
tuple comes from sections of that scheme. -/
def ProjectiveHolomorphic (φ : ComplexPoint P → ComplexPoint Q) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J)
      (a : ComplexPoint P → V I) (b : ComplexPoint Q → V J) (d m : ℕ)
      (_ : TopologicalSpace (ComplexPoint P)) (_ : TopologicalSpace (ComplexPoint Q))
      (_ : ChartedSpace (Domain d) (ComplexPoint P))
      (_ : ChartedSpace (Domain m) (ComplexPoint Q))
      (X : Analytification P a d) (Y : Analytification Q b m),
    AnalyticOnVarieties X Y φ

theorem projectiveHolomorphic_of_holomorphic [Fintype M] [Fintype N] {d m : ℕ}
    [t₁ : TopologicalSpace (ComplexPoint P)] [t₂ : TopologicalSpace (ComplexPoint Q)]
    [c₁ : ChartedSpace (Domain d) (ComplexPoint P)]
    [c₂ : ChartedSpace (Domain m) (ComplexPoint Q)]
    (X : Analytification P u d) (Y : Analytification Q v m)
    {φ : ComplexPoint P → ComplexPoint Q} (hφ : Holomorphic d m φ) :
    ProjectiveHolomorphic φ :=
  ⟨M,N,‹Fintype M›,‹Fintype N›,u,v,d,m,t₁,t₂,c₁,c₂,X,Y,
    (analyticOnVarieties_iff X Y φ).mpr hφ⟩

theorem ProjectiveHolomorphic.closed {φ : ComplexPoint P → ComplexPoint Q}
    (hφ : ProjectiveHolomorphic φ) :
    ZariskiClosedPairs {p : ComplexPoint P × ComplexPoint Q | φ p.1 = p.2} := by
  obtain ⟨I,J,fi,fj,a,b,d,m,t₁,t₂,c₁,c₂,X,Y,h⟩ := hφ
  have := X.compact
  have := X.manifold
  exact projectiveProduct_closed X.coords Y.coords
    (projectiveHolomorphicGraphClosed X.embedding Y.embedding
      ((analyticOnVarieties_iff X Y φ).mp h))

/-- A morphism to a separated variety, or a holomorphic map between
the two projective analytifications. -/
def GeometricMap (φ : ComplexPoint P → ComplexPoint Q) : Prop :=
  (AlgebraicGeometry.IsSeparated Q.hom ∧
    ∃ f : P ⟶ Q, ∀ x, φ x = x ≫ f) ∨ ProjectiveHolomorphic φ

theorem GeometricMap.closed {φ : ComplexPoint P → ComplexPoint Q} (hφ : GeometricMap φ) :
    ZariskiClosedPairs {p : ComplexPoint P × ComplexPoint Q | φ p.1 = p.2} := by
  rcases hφ with ⟨hs,f,h⟩|h
  · simpa only [h] using algebraicGraph f
  · exact h.closed

/-- Proposition 5.23(ii), closedness of the equivariance equation
as an algebraic condition on pairs of elements of the acting groups. -/
theorem closedFiberEquivarianceLocus [GrpObj G] [GrpObj H]
    (hG : ReducedFiniteType G) (hH : ReducedFiniteType H)
    (hP : SmoothQuasiProjective P) (hQ : SmoothQuasiProjective Q)
    (A : AlgebraicAction G P) (B : AlgebraicAction H Q)
    (φ : ComplexPoint P → ComplexPoint Q) (hφ : GeometricMap φ) (y : ComplexPoint P) :
    ZariskiClosedPairs {p : ComplexPoint G × ComplexPoint H |
      φ (A.onPoints p.1 y) = B.onPoints p.2 (φ y)} :=
  isZariskiClosed_orbitIncidence hG hH hP hQ A B y (φ y)
    {z | φ z.1 = z.2} hφ.closed

end ProductScheme

/-- Specialization to the faithful matrix coordinates of Definition
5.20. The index tracks the entries of a matrix and of its inverse. -/
def AlgebraicOrbits {Z : KahlerBase} (X : ReductiveOfKahlerType Z)
    (u : X.Y.carrier → V I) : Prop :=
  ∀ y, LocalCoordinates X.G.coord (fun g => (u (X.act g y)).ofLp)

universe w
variable {Z : KahlerBase.{w}} {X₁ X₂ : ReductiveOfKahlerType Z}
    {u₁ : X₁.Y.carrier → V I} {u₂ : X₂.Y.carrier → V J}

/-- The actual equivariance locus for a flat bundle morphism, in the
paired matrix coordinates used in the joint monodromy closure. -/
theorem closedFlatLocus (F : FlatMorphism X₁ X₂)
    (h₁ : AlgebraicOrbits X₁ u₁) (h₂ : AlgebraicOrbits X₂ u₂)
    (h : Alternatives u₁ u₂ F.ψ.toFun) (y : X₁.Y.carrier) :
    let S := {g : X₁.G.Points × X₂.G.Points |
      F.ψ (X₁.act g.1 y) = X₂.act g.2 (F.ψ y)}
    zar (pairCoords X₁.G.coord X₂.G.coord) S = S :=
  closed_chart (r := fun g => X₁.act g y) (t := fun g => X₂.act g (F.ψ y))
    h (h₁ y) (h₂ (F.ψ y))

/-- Pass from the paired monodromy to every point of its actual
algebraic closure. Membership in the two endpoint groups is proved
by the paired projection theorem. -/
theorem flat_joint_equivariance (F : FlatMorphism X₁ X₂)
    (h₁ : AlgebraicOrbits X₁ u₁) (h₂ : AlgebraicOrbits X₂ u₂)
    (h : Alternatives u₁ u₂ F.ψ.toFun)
    (g : LinearUnits X₁.G.n × LinearUnits X₂.G.n)
    (hg : g ∈ jointMonodromyClosure X₁ X₂) (y : X₁.Y.carrier) :
    F.ψ (X₁.act ⟨g.1,(joint_monodromy_in_product X₁ X₂ g hg).1⟩ y) =
      X₂.act ⟨g.2,(joint_monodromy_in_product X₁ X₂ g hg).2⟩ (F.ψ y) := by
  let S := {r : X₁.G.Points × X₂.G.Points |
    F.ψ (X₁.act r.1 y) = X₂.act r.2 (F.ψ y)}
  let g' : X₁.G.Points × X₂.G.Points :=
    (⟨g.1,(joint_monodromy_in_product X₁ X₂ g hg).1⟩,
     ⟨g.2,(joint_monodromy_in_product X₁ X₂ g hg).2⟩)
  have he : zar (pairCoords X₁.G.coord X₂.G.coord) S = S := closedFlatLocus F h₁ h₂ h y
  change g' ∈ S
  rw [← he]
  intro P hP
  change g ∈ productZarClosure ((pairedMonodromy X₁ X₂).range :
    Set (LinearUnits X₁.G.n × LinearUnits X₂.G.n)) at hg
  apply hg P
  rintro _ ⟨γ,rfl⟩
  exact hP (X₁.ρ γ,X₂.ρ γ) (F.equivariant γ y)

end ComplexFiberBundle.Geometry.FlatBundles.Equivariance
end
