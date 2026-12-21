import NonlinearBKNMorphism.Algebra.LieAlgebras.ComplexPeriods
import NonlinearBKNMorphism.Algebra.LieTheory.CompactGroupCentralCover
import NonlinearBKNMorphism.Algebra.LieTheory.CentralQuotientHolomorphicExtension
import Mathlib.Tactic.Ring

/-!
Li–Sheng, arXiv:2602.13838v3, Associated bundles, Definition 2.34,
line 1051.

We use the covering construction of the complexification of a compact
connected real Lie group. In angular coordinates its real Lie covering
is ℝʳ × P. The complexified covering is ℂʳ × S, where P is a compact
real form of S. The group of real periods is included by (t,p) ↦ (it,p).
Dividing the complexified covering by these periods constructs K^ℂ.
The period construction is an intermediate description. The final
complexification predicate uses the universal extension property for
smooth homomorphisms into complex Lie groups. The forward proof uses
CompactFormProductRetraction and CentralQuotientHolomorphicExtension.
The converse uses CompactGroupCentralCover and uniqueness of universal
extensions to identify the resulting complex quotient with G.

The parent application is the splitting lemma lem:reductive_finite_split.
Complete reducibility of holomorphic representations and the associated
bundle splitting are separate steps beyond this definition.
-/

noncomputable section
open Set Filter Topology TopologicalSpace ChartedSpace IsManifold
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.Algebra.SemisimpleAdjointCovering
open NzLean.Algebra.CompactFormPolarRetraction
open ComplexFiberBundle.Algebra.LieGroups.CompactIntegration

namespace ComplexFiberBundle.Algebra.LieAlgebras

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u

private theorem connectedComponent_eq_univ {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] (x : X) : connectedComponent x = univ := by
  apply Set.eq_univ_of_forall
  intro y
  exact isPreconnected_univ.subset_connectedComponent (mem_univ x) (mem_univ y)

namespace Reductive

private theorem groupTopology (G : ComplexManifold) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] : IsTopologicalGroup G.carrier := by
  exact { continuous_mul := (contMDiff_mul (I := 𝓘(ℂ,G.model)) (n := ⊤)).continuous
          continuous_inv := (contMDiff_inv (I := 𝓘(ℂ,G.model)) (n := ⊤)).continuous }

/-- A holomorphic covering in exponential coordinates. The inverse
conditions give the quotient its actual local complex Lie charts. -/
def HolomorphicCover (G S : ComplexManifold.{u}) (r : ℕ) (U : Set G.carrier)
    (F : (Fin r → ℂ) × S.carrier → G.carrier) : Prop :=
  Set.range F = U ∧
  ContMDiff ((𝓘(ℂ,Fin r → ℂ)).prod (𝓘(ℂ,S.model))) 𝓘(ℂ,G.model) ⊤ F ∧
  ∀ x, ∃ b : G.carrier → (Fin r → ℂ) × S.carrier,
    ContMDiffAt 𝓘(ℂ,G.model) ((𝓘(ℂ,Fin r → ℂ)).prod (𝓘(ℂ,S.model))) ⊤ b (F x) ∧
    (∀ᶠ z in 𝓝 x, b (F z) = z) ∧ (∀ᶠ y in 𝓝 (F x), F (b y) = y)

private theorem holomorphicSheets {G S : ComplexManifold.{u}} {r : ℕ}
    {U : Set G.carrier} {F : (Fin r → ℂ) × S.carrier → G.carrier}
    (h : HolomorphicCover G S r U F) : HasSheets F := by
  intro x
  obtain ⟨b,_,hl,_⟩ := h.2.2 x
  obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp hl
  refine ⟨V,ho,hx,?_⟩
  intro a ha c hc e
  exact (show b (F a) = a from hV ha).symm.trans
    ((congrArg b e).trans (show b (F c) = c from hV hc))

/-- The finite central quotient description. The homomorphism q
identifies the quotient by its kernel with the specified open subgroup U.
The coordinate covering uses the ordinary complex exponential on each
of the r factors of the torus, including the empty product for r = 0. -/
def TorusPresentation (G : ComplexManifold.{u}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] (U : Set G.carrier) : Prop :=
  ∃ (r : ℕ) (S : ComplexManifold.{u}) (_ : Group S.carrier)
    (_ : LieGroup 𝓘(ℂ,S.model) ⊤ S.carrier) (_ : ConnectedSpace S.carrier),
    SemisimpleAtIdentity S ∧
    ∃ q : (Fin r → ℂˣ) × S.carrier →* G.carrier,
      (q.ker : Set ((Fin r → ℂˣ) × S.carrier)).Finite ∧
      q.ker ≤ Subgroup.center ((Fin r → ℂˣ) × S.carrier) ∧
      HolomorphicCover G S r U (fun z => q (expPoint z))

/-- The compact semisimple factor of a real Lie covering, with its
complex Lie algebra integration. The real form conditions provide the
unique decomposition into real and imaginary tangent vectors. -/
def CompactFactor (S : ComplexManifold.{u}) [Group S.carrier]
    [LieGroup 𝓘(ℂ,S.model) ⊤ S.carrier] [ConnectedSpace S.carrier]
    (V : Submodule ℝ S.model) (P : Subgroup S.carrier) [ChartedSpace V P]
    [LieGroup 𝓘(ℝ,V) ∞ P] : Prop :=
  letI : IsTopologicalGroup S.carrier := groupTopology S
  letI : LieGroup 𝓘(ℂ,S.model) ∞ S.carrier := inferInstance
  letI : CompleteSpace S.model := FiniteDimensional.completeSpace ℂ S.model
  SemisimpleAtIdentity S ∧
  (∃ B, RealForm B V ∧ CompactRealization S B V P ∧
    ∀ x y : GroupLieAlgebra 𝓘(ℂ,S.model) S.carrier,
      B x y = (⁅x,y⁆ : GroupLieAlgebra 𝓘(ℂ,S.model) S.carrier)) ∧
  ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,S.model) ∞ P.subtype ∧
  ∀ x : V, mfderiv 𝓘(ℝ,V) 𝓘(ℝ,S.model) P.subtype 1 x = x.val

/-- The product atlas in the vector coordinates of the angular covering. -/
private abbrev angularCharts (r : ℕ) (V P : Type*) [TopologicalSpace V]
    [TopologicalSpace P] [ChartedSpace V P] :
    ChartedSpace ((Fin r → ℝ) × V) ((Fin r → ℝ) × P) :=
  inferInstanceAs (ChartedSpace (ModelProd (Fin r → ℝ) V) ((Fin r → ℝ) × P))

/-- A compact real group presented by its angular Lie covering.
The condition Angular normalizes the coordinates of the central circles.
The kernel of p can be infinite. -/
def CompactLieCover (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : ℕ} {P K : Type*} [Group P] [TopologicalSpace P] [ChartedSpace V P]
    [Group K] [TopologicalSpace K] (p : (Fin r → ℝ) × P → K) : Prop :=
  letI := angularCharts r V P
  p (0,1) = 1 ∧ ProductLaw p ∧ Angular p ∧ Function.Surjective p ∧
  Continuous p ∧ IsOpenMap p ∧ HasSheets p ∧ RealLieAtlas ((Fin r → ℝ) × V) p

namespace PeriodConstruction

/-- The period construction of the complexification of K. The map i
embeds the real group and F integrates the complexified covering. Its
periods are exactly the images of the periods of the real covering. -/
def IsComplexificationOf (G : ComplexManifold.{u}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] (U : Set G.carrier)
    (K : Type u) [Group K] [TopologicalSpace K] : Prop :=
  ∃ (r : ℕ) (S : ComplexManifold.{u}) (_ : Group S.carrier)
    (_ : LieGroup 𝓘(ℂ,S.model) ⊤ S.carrier) (_ : ConnectedSpace S.carrier)
    (V : Submodule ℝ S.model) (P : Subgroup S.carrier)
    (_ : ChartedSpace V P) (_ : LieGroup 𝓘(ℝ,V) ∞ P)
    (p : (Fin r → ℝ) × P → K),
    CompactFactor S V P ∧ CompactLieCover V p ∧
    ∃ (i : K →* G.carrier) (F : (Fin r → ℂ) × S.carrier → G.carrier),
      Function.Injective i ∧ Continuous i ∧
      (∀ a, F (realPoint P a) = i (p a)) ∧
      HolomorphicCover G S r U F ∧ F (0,1) = 1 ∧ ProductLaw F ∧
      ∀ z, F z = 1 ↔ z ∈ complexPeriods P p

/-- Existence of a compact real Lie group with the given complexification. -/
def CompactComplexification (G : ComplexManifold.{u}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] (U : Set G.carrier) : Prop :=
  ∃ (K : Type u) (_ : Group K) (_ : TopologicalSpace K),
    IsTopologicalGroup K ∧ T2Space K ∧ CompactSpace K ∧ IsComplexificationOf G U K

theorem realCoverOfAngles (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : ℕ} {P K : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [ChartedSpace V P] [LieGroup 𝓘(ℝ,V) ∞ P]
    [Group K] [TopologicalSpace K] [T2Space K]
    (p : (Fin r → ℝ) × P → K) (p₀ : p (0,1) = 1)
    (mul : ProductLaw p) (per : Angular p) (onto : Function.Surjective p)
    (hp : Continuous p) (loc : HasSheets p) :
    CompactSpace K ∧ CompactLieCover V p := by
  let A := (Fin r → ℝ) × P
  let E := (Fin r → ℝ) × V
  let I := (𝓘(ℝ,Fin r → ℝ)).prod (𝓘(ℝ,V))
  have he : 𝓘(ℝ,E) = I := modelWithCornersSelf_prod
  have hprod : IsManifold I ∞ A := by
    dsimp only [I,A]
    infer_instance
  letI : ChartedSpace E A := angularCharts r V P
  letI : IsManifold 𝓘(ℝ,E) ∞ A := by
    rw [he]
    exact hprod
  let m : A × A → A := fun z => (z.1.1 + z.2.1,z.1.2 * z.2.2)
  let j : A → A := fun a => (-a.1,a.2⁻¹)
  have hm : ContMDiff ((𝓘(ℝ,E)).prod (𝓘(ℝ,E))) 𝓘(ℝ,E) ∞ m := by
    rw [he]
    have a : ContMDiff (I.prod I) I ∞ (@Prod.fst A A) := contMDiff_fst
    have b : ContMDiff (I.prod I) I ∞ (@Prod.snd A A) := contMDiff_snd
    have a₁ : ContMDiff (I.prod I) 𝓘(ℝ,Fin r → ℝ) ∞
        (fun z : A × A => z.1.1) := contMDiff_fst.comp a
    have b₁ : ContMDiff (I.prod I) 𝓘(ℝ,Fin r → ℝ) ∞
        (fun z : A × A => z.2.1) := contMDiff_fst.comp b
    have a₂ : ContMDiff (I.prod I) 𝓘(ℝ,V) ∞
        (fun z : A × A => z.1.2) := contMDiff_snd.comp a
    have b₂ : ContMDiff (I.prod I) 𝓘(ℝ,V) ∞
        (fun z : A × A => z.2.2) := contMDiff_snd.comp b
    exact (a₁.add b₁).prodMk (a₂.mul b₂)
  have hj : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ j := by
    rw [he]
    have a : ContMDiff I 𝓘(ℝ,Fin r → ℝ) ∞ (fun x : A => x.1) := contMDiff_fst
    have b : ContMDiff I 𝓘(ℝ,V) ∞ (fun x : A => x.2) := contMDiff_snd
    exact a.neg.prodMk b.inv
  have pm (a b : A) : p (m (a,b)) = p a * p b := mul _ _ _ _
  have pj (a : A) : p (j a) = (p a)⁻¹ := product_inv p p₀ mul _ _
  have cancel (a b : A) : m (m (a,j a),b) = b := by
    apply Prod.ext
    · change (a.1 + -a.1) + b.1 = b.1
      rw [add_neg_cancel,zero_add]
    · change a.2 * a.2⁻¹ * b.2 = b.2
      rw [mul_inv_cancel,one_mul]
  obtain ⟨ck,opn,atlas⟩ := realCoverCharts E p m j hp loc hm hj pm pj cancel
    (compactRepresentatives p per onto)
  exact ⟨ck,p₀,mul,per,onto,hp,opn,loc,atlas⟩

/-- Every finite central quotient has the compact real form obtained
by restricting its projection to the real angular covering. -/
theorem compact_of_torus (G : ComplexManifold.{u}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] (U : Set G.carrier) :
    TorusPresentation G U → CompactComplexification G U := by
  rintro ⟨r,S,gs,ls,cs,ss,q,fin,cent,hol⟩
  letI : Group S.carrier := gs
  letI : LieGroup 𝓘(ℂ,S.model) ⊤ S.carrier := ls
  letI : ConnectedSpace S.carrier := cs
  letI : IsTopologicalGroup G.carrier := groupTopology G
  letI : IsTopologicalGroup S.carrier := groupTopology S
  letI : LieGroup 𝓘(ℂ,S.model) ∞ S.carrier := inferInstance
  letI : CompleteSpace S.model := FiniteDimensional.completeSpace ℂ S.model
  obtain ⟨B,hB,⟨V,P,form,realized⟩,_⟩ := compactFormProductRetraction S ss
  letI : CompactSpace P := realized.1
  have hc : Subgroup.center S.carrier ≤ P := realized.2.2.2.1
  obtain ⟨atlas,lp,inc,dinc,_⟩ := realized.2.2.1
  letI : ChartedSpace V P := atlas
  letI : LieGroup 𝓘(ℝ,V) ∞ P := lp
  have factor : CompactFactor S V P := ⟨ss,⟨B,form,realized,hB⟩,inc,dinc⟩
  let F : (Fin r → ℂ) × S.carrier → G.carrier := fun z => q (expPoint z)
  have F₀ : F (0,1) = 1 :=
    (congrArg q (expPoint_zero r S.carrier)).trans (map_one q)
  have Fm : ProductLaw F := by
    intro x y s t
    exact (congrArg q (expPoint_mul x y s t)).trans (map_mul q _ _)
  let f : (Fin r → ℝ) × P → G.carrier := fun a => F (realPoint P a)
  have f₀ : f (0,1) = 1 := by
    change F (imaginary (0 : Fin r → ℝ),1) = 1
    rw [imaginary_zero]
    exact F₀
  have fm : ProductLaw f := by
    intro x y s t
    change F (imaginary (x + y),s.val * t.val) =
      F (imaginary x,s.val) * F (imaginary y,t.val)
    rw [imaginary_add]
    exact Fm _ _ _ _
  let K : Subgroup G.carrier := {
    carrier := Set.range f
    one_mem' := ⟨(0,1),f₀⟩
    mul_mem' := by
      rintro _ _ ⟨⟨x,s⟩,rfl⟩ ⟨⟨y,t⟩,rfl⟩
      exact ⟨(x + y,s * t),fm x y s t⟩
    inv_mem' := by
      rintro _ ⟨⟨x,s⟩,rfl⟩
      exact ⟨(-x,s⁻¹),product_inv f f₀ fm x s⟩ }
  let p : (Fin r → ℝ) × P → K := fun a => ⟨f a,a,rfl⟩
  have p₀ : p (0,1) = 1 := Subtype.ext f₀
  have pm : ProductLaw p := fun x y s t => Subtype.ext (fm x y s t)
  have per : Angular p := by
    intro x y a e
    apply Subtype.ext
    exact congrArg q (show expPoint (realPoint P (x,a)) =
      expPoint (realPoint P (y,a)) from Prod.ext e rfl)
  have onto : Function.Surjective p := by
    intro k
    obtain ⟨a,ha⟩ := (show k.val ∈ Set.range f from k.property)
    exact ⟨a,Subtype.ext ha⟩
  have cf : Continuous f := hol.2.1.continuous.comp (continuous_realPoint r P)
  have cp : Continuous p := cf.subtype_mk _
  have loc : HasSheets p := by
    intro a
    obtain ⟨W,hW,hw,hi⟩ := holomorphicSheets hol (realPoint P a)
    refine ⟨realPoint P ⁻¹' W,hW.preimage (continuous_realPoint r P),hw,?_⟩
    intro b hb c hc' e
    exact realPoint_injective P (hi hb hc' (congrArg (fun k : K => k.val) e))
  obtain ⟨ck,cover⟩ := realCoverOfAngles V p p₀ pm per onto cp loc
  refine ⟨↥K,inferInstance,inferInstance,inferInstance,inferInstance,ck,
    r,S,gs,ls,cs,V,P,atlas,lp,p,factor,cover,K.subtype,F,
    ?_,continuous_subtype_val,fun _ => rfl,hol,F₀,Fm,?_⟩
  · intro x y h
    exact Subtype.ext h
  · intro z
    constructor
    · intro hz
      obtain ⟨a,ha⟩ := periodsAreReal P hc q fin cent z hz
      refine ⟨a,?_,ha⟩
      change p a = 1
      apply Subtype.ext
      change F (realPoint P a) = 1
      rw [ha]
      exact hz
    · rintro ⟨a,ha,rfl⟩
      exact congrArg (fun k : K => k.val) (show p a = 1 from ha)

/-- The complexified real periods descend along exponentiation. Their
representatives in the compact angular box form a finite set. -/
theorem torus_of_compact (G : ComplexManifold.{u}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] (U : Set G.carrier) :
    CompactComplexification G U → TorusPresentation G U := by
  rintro ⟨K,gk,tk,_,sep,_,r,S,gs,ls,cs,V,P,atlas,lp,p,factor,cover,
    i,F,_,_,_,hol,F₀,Fm,ker⟩
  letI : Group K := gk
  letI : TopologicalSpace K := tk
  letI : T2Space K := sep
  letI : Group S.carrier := gs
  letI : LieGroup 𝓘(ℂ,S.model) ⊤ S.carrier := ls
  letI : ConnectedSpace S.carrier := cs
  letI : IsTopologicalGroup S.carrier := groupTopology S
  letI : ChartedSpace V P := atlas
  letI : LieGroup 𝓘(ℝ,V) ∞ P := lp
  obtain ⟨ss,⟨B,_,realized,_⟩,_,_⟩ := factor
  letI : CompactSpace P := realized.1
  obtain ⟨p₀,_,per,_,hp,_,loc,_⟩ := cover
  obtain ⟨q,fin,cent,eq⟩ := coverOfPeriods P p p₀ per hp loc F F₀ Fm ker
    (holomorphicSheets hol)
  refine ⟨r,S,gs,ls,cs,ss,q,fin,cent,?_⟩
  rw [eq]
  exact hol

/-- The two descriptions in the connected clause of Definition 2.34. -/
theorem presentation_iff_complexification (G : ComplexManifold.{u}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] (U : Set G.carrier) :
    TorusPresentation G U ↔ CompactComplexification G U :=
  ⟨compact_of_torus G U,torus_of_compact G U⟩

end PeriodConstruction

open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Algebra.LieGroups.CentralCover
open ComplexFiberBundle.Algebra.LieGroups.CentralExtension
open NzLean.Algebra.RealFormDifferentialExtension
open NzLean.Algebra.CoveringRetractionAndTorusProduct
/-- The ordinary universal complexification of a compact real Lie group.
The universal quantifier in ComplexificationMap ranges over complex Lie
groups and the restriction equation is equality of homomorphisms. -/
def CompactComplexification (G : ComplexManifold.{u}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] : Prop :=
  ∃ (E K : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (_ : Group K) (_ : TopologicalSpace K)
    (_ : IsTopologicalGroup K) (_ : T2Space K) (_ : CompactSpace K)
    (_ : ChartedSpace E K) (_ : IsManifold 𝓘(ℝ,E) ∞ K)
    (_ : LieGroup 𝓘(ℝ,E) ∞ K) (i : K →* G.carrier),
    ComplexificationMap E K G i

private abbrev angleAtlas (X E S : Type*) [TopologicalSpace X]
    [TopologicalSpace E] [TopologicalSpace S] [ChartedSpace E S] :
    ChartedSpace (X × E) (Multiplicative X × S) :=
  inferInstanceAs (ChartedSpace (ModelProd X E) (X × S))

private theorem angleLieGroup (𝕜 X E S : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [Group S] [TopologicalSpace S] [ChartedSpace E S]
    (n : WithTop ENat) [LieGroup 𝓘(𝕜,E) n S] :
    letI := angleAtlas X E S
    LieGroup 𝓘(𝕜,X × E) n (Multiplicative X × S) := by
  let I := (𝓘(𝕜,X)).prod (𝓘(𝕜,E))
  have he : 𝓘(𝕜,X × E) = I := modelWithCornersSelf_prod
  have hp : IsManifold I n (X × S) := by dsimp only [I]; infer_instance
  letI := angleAtlas X E S
  letI : IsManifold 𝓘(𝕜,X × E) n (Multiplicative X × S) := by rw [he]; exact hp
  have hm : ContMDiff ((𝓘(𝕜,X × E)).prod (𝓘(𝕜,X × E))) 𝓘(𝕜,X × E) n
      (fun z : (Multiplicative X × S) × (Multiplicative X × S) => z.1 * z.2) := by
    rw [he]
    have a : ContMDiff (I.prod I) I n (@Prod.fst (X × S) (X × S)) := contMDiff_fst
    have b : ContMDiff (I.prod I) I n (@Prod.snd (X × S) (X × S)) := contMDiff_snd
    have a₁ : ContMDiff (I.prod I) 𝓘(𝕜,X) n
        (fun z : (X × S) × (X × S) => z.1.1) := contMDiff_fst.comp a
    have b₁ : ContMDiff (I.prod I) 𝓘(𝕜,X) n
        (fun z : (X × S) × (X × S) => z.2.1) := contMDiff_fst.comp b
    have a₂ : ContMDiff (I.prod I) 𝓘(𝕜,E) n
        (fun z : (X × S) × (X × S) => z.1.2) := contMDiff_snd.comp a
    have b₂ : ContMDiff (I.prod I) 𝓘(𝕜,E) n
        (fun z : (X × S) × (X × S) => z.2.2) := contMDiff_snd.comp b
    exact (a₁.add b₁).prodMk (a₂.mul b₂)
  have hi : ContMDiff 𝓘(𝕜,X × E) 𝓘(𝕜,X × E) n
      (fun z : Multiplicative X × S => z⁻¹) := by
    rw [he]
    have a : ContMDiff I 𝓘(𝕜,X) n (@Prod.fst X S) := contMDiff_fst
    have b : ContMDiff I 𝓘(𝕜,E) n (@Prod.snd X S) := contMDiff_snd
    exact a.neg.prodMk b.inv
  exact { contMDiff_mul := hm, contMDiff_inv := hi }

/- The real scalar action on a product agrees with restriction of
scalars from its complex structure. This also identifies the two real
models used for the differential in the extension theorem. -/
private def realFromComplex (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    NormedSpace ℝ E := inferInstance

private theorem realSpaceExt {E : Type*} [NormedAddCommGroup E]
    (A B : NormedSpace ℝ E)
    (h : (letI := A; fun (r : ℝ) (x : E) => r • x) =
      (letI := B; fun (r : ℝ) (x : E) => r • x)) : A = B := by
  first
  | exact Subsingleton.elim _ _
  | cases A
    cases B
    casesm* Module _ _
    casesm* DistribMulAction _ _
    casesm* MulAction _ _
    casesm* SemigroupAction _ _
    casesm* SMul _ _
    congr 8 <;> exact h

private theorem realFromComplex_eq (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [R : NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] :
    R = realFromComplex E := by
  apply realSpaceExt
  funext r x
  change r • x = (r : ℂ) • x
  have h : (r • (1 : ℂ)) • x = r • ((1 : ℂ) • x) := smul_assoc _ _ _
  rw [Complex.real_smul,mul_one,one_smul] at h
  exact h.symm

private theorem realSmooth {E F A H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [TopologicalSpace A] [TopologicalSpace H] [ChartedSpace E A] [ChartedSpace F H]
    {f : A → H} (h : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ⊤ f) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f := by
  intro x
  have t := contMDiffAt_iff.mp (h x)
  apply contMDiffAt_iff.mpr
  refine ⟨t.1,?_⟩
  have a := t.2
  change ContDiffWithinAt ℂ ⊤ (fun v => chartAt F (f x) (f ((chartAt E x).symm v)))
    (Set.range (id : E → E)) (chartAt E x x) at a
  change ContDiffWithinAt ℝ ∞ (fun v => chartAt F (f x) (f ((chartAt E x).symm v)))
    (Set.range (id : E → E)) (chartAt E x x)
  rw [Set.range_id,contDiffWithinAt_univ] at a ⊢
  exact (a.restrict_scalars ℝ).of_le le_top

/- A complex differentiable homomorphism is analytic. Products of
one-variable coordinate curves give local coordinates at the identity.
On each such curve analyticity follows from the Cauchy integral theorem. -/
private theorem analyticHom {E F A H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [Group A] [TopologicalSpace A] [ChartedSpace E A] [LieGroup 𝓘(ℂ,E) ⊤ A]
    [Group H] [TopologicalSpace H] [ChartedSpace F H] [LieGroup 𝓘(ℂ,F) ⊤ H]
    (f : A →* H) (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,F) f) :
    ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ⊤ f := by
  classical
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  letI : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  let c := chartAt E (1 : A)
  let a := c 1
  have hc : (1 : A) ∈ c.source := mem_chart_source E _
  have ha : a ∈ c.target := c.map_source hc
  have ca : c.symm a = 1 := c.left_inv hc
  let good := fun L : E →L[ℂ] E => ∃ p : E → A,
    p 0 = 1 ∧ ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ⊤ p 0 ∧
    HasFDerivAt (fun z => c (p z)) L 0 ∧
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ⊤ (f ∘ p) 0
  have gz : good 0 := by
    refine ⟨fun _ => 1,rfl,contMDiffAt_const,?_,contMDiffAt_const⟩
    exact hasFDerivAt_const (𝕜 := ℂ) (c 1) (0 : E)
  have add (L M : E →L[ℂ] E) (hL : good L) (hM : good M) : good (L+M) := by
    obtain ⟨p,p0,cp,dp,fp⟩ := hL
    obtain ⟨q,q0,cq,dq,fq⟩ := hM
    refine ⟨fun z => p z * q z,by change p 0 * q 0 = 1; rw [p0,q0,mul_one],cp.mul cq,?_,?_⟩
    · let m := fun z : E × E => c (p z.1 * q z.2)
      have h₁ : ContMDiffAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) ⊤ (@Prod.fst E E) 0 :=
        contMDiffAt_iff_contDiffAt.mpr (ContinuousLinearMap.fst ℂ E E).contDiff.contDiffAt
      have h₂ : ContMDiffAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) ⊤ (@Prod.snd E E) 0 :=
        contMDiffAt_iff_contDiffAt.mpr (ContinuousLinearMap.snd ℂ E E).contDiff.contDiffAt
      have hit : p 0 * q 0 ∈ c.source := by rw [p0,q0,mul_one]; exact hc
      have dm : ContDiffAt ℂ ⊤ m 0 := contMDiffAt_iff_contDiffAt.mp
        ((smoothChart (𝕜 := ℂ) (n := ⊤) (1 : A) hit).comp 0
          ((cp.comp 0 h₁).mul (cq.comp 0 h₂)))
      let D := fderiv ℂ m 0
      have hd : HasFDerivAt m D 0 := (dm.differentiableAt (by simp)).hasFDerivAt
      have dl : D.comp (ContinuousLinearMap.inl ℂ E E) = L := by
        have h : HasFDerivAt (fun z => m (z,0)) (D.comp (ContinuousLinearMap.inl ℂ E E)) 0 :=
          hd.comp (f := ⇑(ContinuousLinearMap.inl ℂ E E)) 0 (ContinuousLinearMap.inl ℂ E E).hasFDerivAt
        simp only [m,q0,mul_one] at h
        exact h.unique dp
      have dr : D.comp (ContinuousLinearMap.inr ℂ E E) = M := by
        have h : HasFDerivAt (fun z => m (0,z)) (D.comp (ContinuousLinearMap.inr ℂ E E)) 0 :=
          hd.comp (f := ⇑(ContinuousLinearMap.inr ℂ E E)) 0 (ContinuousLinearMap.inr ℂ E E).hasFDerivAt
        simp only [m,p0,one_mul] at h
        exact h.unique dq
      let J := (ContinuousLinearMap.id ℂ E).prod (ContinuousLinearMap.id ℂ E)
      have ej : D.comp J = L + M := by
        rw [← dl,← dr]
        ext z
        change D (z,z) = D (z,0) + D (0,z)
        rw [← map_add]
        exact congrArg D (Prod.ext (add_zero z).symm (zero_add z).symm)
      rw [← ej]
      exact hd.comp (f := ⇑J) 0 J.hasFDerivAt
    · simpa only [Function.comp_def,map_mul,Pi.mul_def] using fp.mul fq
  have axis (l : E →L[ℂ] ℂ) (v : E) : good (l.smulRight v) := by
    let j := fun z : ℂ => a + z • v
    let q := fun z : ℂ => c.symm (j z)
    have j0 : j 0 = a := by simp only [j,zero_smul,add_zero]
    have q0 : q 0 = 1 := by simp only [q,j0,ca]
    have cj : ContDiff ℂ ⊤ j := contDiff_const.add (contDiff_id.smul contDiff_const)
    have cj' : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,E) ⊤ j :=
      fun _ => contMDiffAt_iff_contDiffAt.mpr cj.contDiffAt
    have hit : j 0 ∈ c.target := by rw [j0]; exact ha
    have cq : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,E) ⊤ q 0 :=
      (smoothChartInverse (𝕜 := ℂ) (n := ⊤) (1 : A) hit).comp 0 (cj' 0)
    let d := chartAt F (f (q 0))
    have hd : f (q 0) ∈ d.source := mem_chart_source F _
    have tend : ContinuousAt (fun z => f (q z)) 0 :=
      hf.continuous.continuousAt.comp cq.continuousAt
    have hs : ∀ᶠ z in 𝓝 (0 : ℂ), f (q z) ∈ d.source := tend (d.open_source.mem_nhds hd)
    have ht : ∀ᶠ z in 𝓝 (0 : ℂ), j z ∈ c.target :=
      cj.continuous.continuousAt (c.open_target.mem_nhds hit)
    let w := fun z => d (f (q z))
    have dw : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ w z := by
      filter_upwards [hs,ht] with z hz hz'
      have aq : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,E) ⊤ q z :=
        (smoothChartInverse (𝕜 := ℂ) (n := ⊤) (1 : A) hz').comp z (cj' z)
      have ad : ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ,F) ⊤ d (f (q z)) :=
        smoothChart (f (q 0)) hz
      exact mdifferentiableAt_iff_differentiableAt.mp
        ((ad.mdifferentiableAt (by simp)).comp z
          ((hf _).comp z (aq.mdifferentiableAt (by simp))))
    obtain ⟨U,hU,ho,h0⟩ := mem_nhds_iff.mp dw
    have da : DifferentiableOn ℂ w U := fun z hz =>
      (show DifferentiableAt ℂ w z from hU hz).differentiableWithinAt
    have aw : AnalyticAt ℂ w 0 := da.analyticAt (ho.mem_nhds h0)
    have cw : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,F) ⊤ w 0 :=
      contMDiffAt_iff_contDiffAt.mpr aw.contDiffAt
    have fq : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,F) ⊤ (f ∘ q) 0 := by
      have h := smoothChartInverse (𝕜 := ℂ) (n := ⊤) (f (q 0)) (d.map_source hd)
      apply (h.comp 0 cw).congr_of_eventuallyEq
      exact hs.mono fun z hz => (d.left_inv hz).symm
    have cl : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ⊤ l 0 :=
      contMDiffAt_iff_contDiffAt.mpr l.contDiff.contDiffAt
    have cp : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ⊤ (q ∘ l) 0 := by
      have h : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,E) ⊤ q (l 0) := by rw [map_zero]; exact cq
      exact h.comp 0 cl
    refine ⟨q ∘ l,by rw [Function.comp_apply,map_zero,q0],cp,?_,?_⟩
    · have base : HasFDerivAt (fun z => a + (l.smulRight v) z) (l.smulRight v) 0 :=
        (l.smulRight v).hasFDerivAt.const_add a
      apply base.congr_of_eventuallyEq
      have tl : Tendsto l (𝓝 0) (𝓝 0) := by simpa only [map_zero] using l.continuous.tendsto 0
      exact (tl.eventually ht).mono fun z hz => c.right_inv hz
    · have h : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,F) ⊤ (f ∘ q) (l 0) := by
        rw [map_zero]; exact fq
      exact h.comp 0 cl
  let b := Module.finBasis ℂ E
  let R := fun i => (b.coord i).toContinuousLinearMap.smulRight (b i)
  have gs (s : Finset (Fin (Module.finrank ℂ E))) : good (∑ i ∈ s, R i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using gz
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact add _ _ (axis _ _) ih
  have sum : (∑ i, R i) = ContinuousLinearMap.id ℂ E := by
    ext z
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.id_apply]
    exact b.sum_repr z
  have gid := gs Finset.univ
  rw [sum] at gid
  obtain ⟨p,p0,cp,dp,fp⟩ := gid
  let t := fun z => c (p z)
  have t0 : t 0 = a := by simp only [t,p0,a]
  have ct : ContDiffAt ℂ ⊤ t 0 := by
    have hit : p 0 ∈ c.source := by rw [p0]; exact hc
    exact contMDiffAt_iff_contDiffAt.mp
      ((smoothChart (𝕜 := ℂ) (n := ⊤) (1 : A) hit).comp 0 cp)
  obtain ⟨s,cs,se,_,sr⟩ := inverseCoordinates le_top ct dp
  rw [t0] at cs se sr
  have one : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ⊤ f 1 := by
    have sc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ⊤ s a := contMDiffAt_iff_contDiffAt.mpr cs
    have cc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ⊤ c 1 := smoothChart 1 hc
    have fc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ⊤ (f ∘ p) (s a) := by rw [se]; exact fp
    apply (fc.comp 1 (sc.comp 1 cc)).congr_of_eventuallyEq
    have tp : Tendsto p (𝓝 0) (𝓝 1) := by rw [← p0]; exact cp.continuousAt
    have ts : Tendsto s (𝓝 a) (𝓝 0) := by rw [← se]; exact cs.continuousAt
    have tc : Tendsto c (𝓝 1) (𝓝 a) := cc.continuousAt
    filter_upwards [c.open_source.eventually_mem hc,tc.eventually sr,
      (tp.comp (ts.comp tc)).eventually (c.open_source.eventually_mem hc)] with z hz he hp'
    exact congrArg f (c.injOn hz hp' he.symm)
  intro x
  have j : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ⊤ (fun z => x⁻¹ * z) x :=
    contMDiffAt_const.mul contMDiffAt_id
  have o : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ⊤ f (x⁻¹*x) := by rw [inv_mul_cancel]; exact one
  have h : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ⊤ (fun z => f x * f (x⁻¹ * z)) x :=
    contMDiffAt_const.mul (o.comp x j)
  simpa only [map_mul,map_inv,← mul_assoc,mul_inv_cancel,one_mul] using h

/-- The case of the extension theorem before dividing by a central
subgroup. Both directions of bijectivity are used. -/
private theorem extensionOnProduct {X E D : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [rE : NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
    [SecondCountableTopology D] [ConnectedSpace D] [ChartedSpace E D]
    [LieGroup 𝓘(ℂ,E) ⊤ D]
    (L : Subgroup D) [CompactSpace L] [ConnectedSpace L] [ChartedSpace X L]
    [LieGroup 𝓘(ℝ,X) ∞ L] (hj : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ L.subtype)
    (split : Function.Bijective (fun z : X × X =>
      differential X E L.subtype z.1 + Complex.I • differential X E L.subtype z.2))
    (loops : OntoFundamentalGroup L)
    (F H : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [SecondCountableTopology H] [ChartedSpace F H] [LieGroup 𝓘(ℂ,F) ⊤ H]
    (k : L →* H) (hk : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,F) ∞ k) :
    ∃! g : D →* H, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ⊤ g ∧ g.comp L.subtype = k := by
  have er : rE = realFromComplex E := realFromComplex_eq E
  subst rE
  letI : LieGroup 𝓘(ℂ,E) ∞ D := inferInstance
  letI : LieGroup 𝓘(ℂ,F) ∞ H := inferInstance
  let Z : Subgroup D := ⊥
  letI : Z.Normal := inferInstanceAs (Subgroup.Normal (⊥ : Subgroup D))
  let W := Z.comap L.subtype
  let π := QuotientGroup.mk' Z
  have hz (x : D) : x ∈ Z ↔ x = 1 := Subgroup.mem_bot
  have hw (x : L) : x ∈ W ↔ x = 1 := by
    constructor
    · intro h
      exact Subtype.ext ((hz _).mp h)
    · intro h
      rw [h]
      exact W.one_mem
  letI : W.Normal := {
    conj_mem := by
      intro a ha b
      rw [(hw a).mp ha,mul_one,mul_inv_cancel]
      exact W.one_mem }
  let τ := QuotientGroup.mk' W
  have fz : (Z : Set D).Finite := (Set.finite_singleton (1 : D)).subset fun x hx => (hz x).mp hx
  have fw : (W : Set L).Finite := (Set.finite_singleton (1 : L)).subset fun x hx => (hw x).mp hx
  have cent (x : D) (hx : x ∈ Z) (y : D) : y*x = x*y := by
    rw [(hz x).mp hx,mul_one,one_mul]
  have hl : (L : Set D) ⊆ connectedComponent (1 : D) := by
    rw [connectedComponent_eq_univ]; exact Set.subset_univ _
  have hd : (Z : Set D) ∩ connectedComponent (1 : D) ⊆ (L : Set D) := by
    intro x hx
    rw [(hz x).mp hx.1]
    exact L.one_mem
  have op : IsOpenQuotientMap π := QuotientGroup.isOpenQuotientMap_mk
  have ot : IsOpenQuotientMap τ := QuotientGroup.isOpenQuotientMap_mk
  letI : ConnectedSpace (D ⧸ Z) := op.surjective.connectedSpace op.continuous
  have bij := restriction_bijective Z fz cent L hl hd hj split loops F H
  obtain ⟨u,hu⟩ := descendHom τ ot.surjective k (by
    intro l h
    have h' : l ∈ W := (QuotientGroup.eq_one_iff _).mp h
    rw [(hw l).mp h',map_one])
  have eu : u.comp τ = k := DFunLike.ext _ _ hu
  have huc : InQuotientCharts τ (ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,F) ∞ (u.comp τ)) := by
    apply (inQuotientCharts_iff W fw _).mpr
    rw [eu]
    exact hk
  obtain ⟨g,hg⟩ := bij.2 ⟨u,huc⟩
  have md : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,F) (g.val.comp π) :=
    (inQuotientCharts_iff Z fz _).mp g.property
  refine ⟨g.val.comp π,⟨analyticHom _ md,?_⟩,?_⟩
  · apply DFunLike.ext
    intro l
    exact (DFunLike.congr_fun (congrArg Subtype.val hg) (τ l)).trans (hu l)
  · rintro v ⟨hv,ev⟩
    obtain ⟨w,ew⟩ := descendHom π op.surjective v (by
      intro x h
      have h' : x ∈ Z := (QuotientGroup.eq_one_iff _).mp h
      rw [(hz x).mp h',map_one])
    have e : w.comp π = v := DFunLike.ext _ _ ew
    have hwd : InQuotientCharts π (MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) (w.comp π)) := by
      apply (inQuotientCharts_iff Z fz _).mpr
      rw [e]
      exact hv.mdifferentiable (by simp)
    have he : restriction X E F H Z fz L hj ⟨w,hwd⟩ = ⟨u,huc⟩ := by
      apply Subtype.ext
      apply DFunLike.ext
      intro y
      obtain ⟨l,rfl⟩ := ot.surjective y
      exact (ew (L.subtype l)).trans ((DFunLike.congr_fun ev l).trans (hu l).symm)
    have eq := bij.1 (he.trans hg.symm)
    have eg : w = g.val := congrArg Subtype.val eq
    rw [← e,eg]

private def imaginaryLinear (r : ℕ) : (Fin r → ℝ) →L[ℝ] (Fin r → ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun := imaginary
    map_add' := imaginary_add
    map_smul' := by
      intro a x
      funext i
      simp only [imaginary,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,
        Complex.real_smul,mul_assoc,RingHom.id_apply] }

/-- Smoothness of the inclusion of angular covering spaces in their
product atlases, before passing to either quotient. -/
private theorem smoothAngularInclusion (r : ℕ) (S : ComplexManifold.{u})
    [Group S.carrier] (V : Submodule ℝ S.model) (P : Subgroup S.carrier)
    [ChartedSpace V P]
    (inc : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,S.model) ∞ P.subtype) :
    letI := angleAtlas (Fin r → ℝ) V P
    letI := angleAtlas (Fin r → ℂ) S.model S.carrier
    ContMDiff 𝓘(ℝ,(Fin r → ℝ) × V) 𝓘(ℝ,(Fin r → ℂ) × S.model) ∞
      (fun z : AngularGroup ℝ r P =>
        (Multiplicative.ofAdd (imaginary z.1.toAdd),z.2.val)) := by
  let I := (𝓘(ℝ,Fin r → ℝ)).prod (𝓘(ℝ,V))
  have a : ContMDiff 𝓘(ℝ,Fin r → ℝ) 𝓘(ℝ,Fin r → ℂ) ∞ (imaginary (r := r)) :=
    fun _ => contMDiffAt_iff_contDiffAt.mpr (imaginaryLinear r).contDiff.contDiffAt
  have hf : ContMDiff I 𝓘(ℝ,Fin r → ℝ) ∞ (@Prod.fst (Fin r → ℝ) P) :=
    contMDiff_fst
  have hs : ContMDiff I 𝓘(ℝ,V) ∞ (@Prod.snd (Fin r → ℝ) P) := contMDiff_snd
  have h := (a.comp hf).prodMk (inc.comp hs)
  rw [modelWithCornersSelf_prod,modelWithCornersSelf_prod]
  exact h

private def realFormLinear (r : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (V : Submodule ℝ E) :
    ((Fin r → ℝ) × V) →L[ℝ] ((Fin r → ℂ) × E) :=
  ((imaginaryLinear r).comp (ContinuousLinearMap.fst ℝ (Fin r → ℝ) V)).prod
    (V.subtypeL.comp (ContinuousLinearMap.snd ℝ (Fin r → ℝ) V))

private theorem realFormSum (r : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (V : Submodule ℝ E)
    (direct : ∀ z : E, ∃! p : V × V, z = p.1.val + Complex.I • p.2.val) :
    Function.Bijective (fun z : ((Fin r → ℝ) × V) × ((Fin r → ℝ) × V) =>
      realFormLinear r V z.1 + Complex.I • realFormLinear r V z.2) := by
  let J := realFormLinear r V
  have zero (x y : (Fin r → ℝ) × V) (h : J x + Complex.I • J y = 0) :
      x = 0 ∧ y = 0 := by
    have h₁ : imaginary x.1 + Complex.I • imaginary y.1 = 0 := congrArg Prod.fst h
    have h₂ : x.2.val + Complex.I • y.2.val = 0 := congrArg Prod.snd h
    obtain ⟨p,_,uniq⟩ := direct 0
    have hzero : (0 : E) = (0 : V).val + Complex.I • (0 : V).val := by
      change (0 : E) = 0 + Complex.I • (0 : E)
      rw [smul_zero,add_zero]
    have hp : (x.2,y.2) = ((0 : V),(0 : V)) :=
      (uniq (x.2,y.2) h₂.symm).trans (uniq (0,0) hzero).symm
    have hx' : x.1 = 0 := by
      funext j
      have e := congrArg Complex.im (congrFun h₁ j)
      simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.add_im,
        Complex.mul_im,Complex.I_re,Complex.I_im,imaginary_im,imaginary_re,
        zero_mul,one_mul,add_zero,Pi.zero_apply,Complex.zero_im] using e
    have hy' : y.1 = 0 := by
      funext j
      have e := congrArg Complex.re (congrFun h₁ j)
      simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.add_re,
        Complex.mul_re,Complex.I_re,Complex.I_im,imaginary_im,imaginary_re,
        zero_mul,one_mul,zero_add,zero_sub,neg_eq_zero,Pi.zero_apply,Complex.zero_re] using e
    have hxp : x.2 = 0 := congrArg Prod.fst hp
    have hyp : y.2 = 0 := congrArg Prod.snd hp
    exact ⟨Prod.ext hx' hxp,Prod.ext hy' hyp⟩
  constructor
  · intro a b h
    have hh : J (a.1-b.1) + Complex.I • J (a.2-b.2) = 0 := by
      rw [map_sub,map_sub,smul_sub,sub_add_sub_comm]
      exact sub_eq_zero.mpr h
    obtain ⟨e₁,e₂⟩ := zero _ _ hh
    exact Prod.ext (sub_eq_zero.mp e₁) (sub_eq_zero.mp e₂)
  · intro z
    obtain ⟨v,e,_⟩ := direct z.2
    refine ⟨((fun j => (z.1 j).im,v.1),(fun j => -(z.1 j).re,v.2)),
      Prod.ext ?_ e.symm⟩
    funext j
    change imaginary (fun k => (z.1 k).im) j +
      Complex.I * imaginary (fun k => -(z.1 k).re) j = z.1 j
    apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.I_re,Complex.I_im,imaginary_re,imaginary_im,
      zero_mul,one_mul,zero_sub,neg_neg,zero_add,add_zero]

/-- In the normalized quotient charts, the real form inclusion has
linearization (t,v) ↦ (it,v). -/
private theorem inclusionDifferential (r : ℕ) (S : ComplexManifold.{u})
    [Group S.carrier] (V : Submodule ℝ S.model) (P : Subgroup S.carrier)
    [ChartedSpace V P] [LieGroup 𝓘(ℝ,V) ∞ P]
    (inc : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,S.model) ∞ P.subtype)
    (dinc : ∀ v : V, mfderiv 𝓘(ℝ,V) 𝓘(ℝ,S.model) P.subtype 1 v = v.val)
    (L : Subgroup ((Fin r → ℂˣ) × S.carrier))
    [ChartedSpace ((Fin r → ℂ) × S.model) ((Fin r → ℂˣ) × S.carrier)]
    [ChartedSpace ((Fin r → ℝ) × V) L]
    (hL : chartAt ((Fin r → ℝ) × V) (1 : L) 1 =
      ((0 : Fin r → ℝ),chartAt V (1 : P) 1))
    (hD : chartAt ((Fin r → ℂ) × S.model) (1 : (Fin r → ℂˣ) × S.carrier) 1 =
      ((0 : Fin r → ℂ),chartAt S.model (1 : S.carrier) 1))
    (sL : ∀ z : (Fin r → ℝ) × V,
      L.subtype ((chartAt ((Fin r → ℝ) × V) (1 : L)).symm z) =
        expPoint (realPoint P (z.1,(chartAt V (1 : P)).symm z.2)))
    (sD : ∀ z : (Fin r → ℂ) × S.model,
      (chartAt ((Fin r → ℂ) × S.model) (1 : (Fin r → ℂˣ) × S.carrier)).symm z =
        expPoint (z.1,(chartAt S.model (1 : S.carrier)).symm z.2)) :
    differential ((Fin r → ℝ) × V) ((Fin r → ℂ) × S.model) L.subtype =
      realFormLinear r V := by
  let X := (Fin r → ℝ) × V
  let E := (Fin r → ℂ) × S.model
  let D := (Fin r → ℂˣ) × S.carrier
  let a := chartAt V (1 : P)
  let b := chartAt S.model (1 : S.carrier)
  let c := chartAt X (1 : L)
  let d := chartAt E (1 : D)
  let u := a 1
  let x : X := (0,u)
  have ha : (1 : P) ∈ a.source := mem_chart_source V _
  have hb : (1 : S.carrier) ∈ b.source := mem_chart_source S.model _
  have au : a.symm u = 1 := a.left_inv ha
  let g := coordMap V S.model P.subtype
  have cg : ContDiffAt ℝ ∞ g u := by
    have hh := (contMDiffAt_iff.mp (inc 1)).2
    change ContDiffWithinAt ℝ ∞ g (Set.range (id : V → V)) u at hh
    rw [Set.range_id,contDiffWithinAt_univ] at hh
    exact hh
  have dg : fderiv ℝ g u = V.subtypeL := by
    apply ContinuousLinearMap.ext
    intro v
    have h := dinc v
    have hm := (inc 1).mdifferentiableAt (by simp)
    simp only [mfderiv,hm,if_true,dif_pos] at h
    first
    | exact h
    | change fderivWithin ℝ g (Set.range (id : V → V)) u v = v.val at h
      rw [Set.range_id,fderivWithin_univ] at h
      exact h
  let w := fun z : X => (imaginary z.1,g z.2)
  have dw : HasFDerivAt w (realFormLinear r V) x := by
    have h : HasFDerivAt g V.subtypeL u := by
      rw [← dg]
      exact (cg.differentiableAt (by simp)).hasFDerivAt
    exact (((imaginaryLinear r).comp (ContinuousLinearMap.fst ℝ (Fin r → ℝ) V)).hasFDerivAt).prodMk
      (h.comp (f := ⇑(ContinuousLinearMap.snd ℝ (Fin r → ℝ) V)) x (ContinuousLinearMap.snd ℝ (Fin r → ℝ) V).hasFDerivAt)
  have wx : w x = d 1 := by
    rw [show d 1 = ((0 : Fin r → ℂ),b 1) from hD]
    change (imaginary (0 : Fin r → ℝ),b (P.subtype (a.symm u))) = (0,b 1)
    rw [imaginary_zero,au,map_one]
  have td : ∀ᶠ z in 𝓝 x, w z ∈ d.target :=
    dw.continuousAt (d.open_target.mem_nhds (by rw [wx]; exact d.map_source (mem_chart_source E _)))
  have ca : ContinuousAt (fun z : X => P.subtype (a.symm z.2)) x := by
    have ts : Tendsto (@Prod.snd (Fin r → ℝ) V) (𝓝 x) (𝓝 u) :=
      continuous_snd.tendsto x
    have ta : Tendsto a.symm (𝓝 u) (𝓝 (a.symm u)) :=
      a.symm.continuousAt (a.map_source ha)
    exact (inc.continuous.tendsto (a.symm u)).comp (ta.comp ts)
  have tb : ∀ᶠ z in 𝓝 x, P.subtype (a.symm z.2) ∈ b.source :=
    ca (b.open_source.mem_nhds (by change P.subtype (a.symm u) ∈ b.source; rw [au,map_one]; exact hb))
  have eq : coordMap X E L.subtype =ᶠ[𝓝 x] w := by
    filter_upwards [td,tb] with z hz hz'
    change d (L.subtype (c.symm z)) = w z
    rw [show L.subtype (c.symm z) = expPoint (realPoint P (z.1,a.symm z.2)) from sL z]
    have he := sD (w z)
    change d.symm (w z) = expPoint (imaginary z.1,b.symm (b (P.subtype (a.symm z.2)))) at he
    rw [b.left_inv hz'] at he
    exact (congrArg d he.symm).trans (d.right_inv hz)
  change fderiv ℝ (coordMap X E L.subtype) (c 1) = _
  rw [show c 1 = x from hL]
  exact (dw.congr_of_eventuallyEq eq).fderiv

/-- Extension from the compact circles times the compact real form.
The angular parametrization is used only to express smoothness. -/
private theorem angularExtension (r : ℕ) (S : ComplexManifold.{u})
    [Group S.carrier] [LieGroup 𝓘(ℂ,S.model) ⊤ S.carrier] [ConnectedSpace S.carrier]
    (V : Submodule ℝ S.model) (P : Subgroup S.carrier)
    [ChartedSpace V P] [LieGroup 𝓘(ℝ,V) ∞ P] (factor : CompactFactor S V P)
    (F H : Type u) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace F H] [LieGroup 𝓘(ℂ,F) ⊤ H]
    (k : (Fin r → ℝ) × P → H) (k0 : k (0,1) = 1) (km : ProductLaw k)
    (per : Angular k)
    (hk : ContMDiff ((𝓘(ℝ,Fin r → ℝ)).prod (𝓘(ℝ,V))) 𝓘(ℝ,F) ∞ k) :
    ∃! g : (Fin r → ℂˣ) × S.carrier →* H,
      ContMDiff ((𝓘(ℂ,Fin r → ℂ)).prod (𝓘(ℂ,S.model))) 𝓘(ℂ,F) ⊤
        (fun z => g (expPoint z)) ∧ ∀ a, g (expPoint (realPoint P a)) = k a := by
  classical
  letI : IsTopologicalGroup S.carrier := groupTopology S
  letI : IsTopologicalGroup H := lieTopology ℂ F H ⊤
  letI : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model
  letI : CompleteSpace S.model := FiniteDimensional.completeSpace ℂ S.model
  letI : LieGroup 𝓘(ℂ,S.model) ∞ S.carrier := inferInstance
  obtain ⟨_,⟨B,form,realized,_⟩,inc,dinc⟩ := factor
  letI : CompactSpace P := realized.1
  letI : ConnectedSpace P := realized.2.1
  letI : IsTopologicalGroup ℂˣ := {
    continuous_inv := Units.continuous_iff.2 ⟨Units.continuous_coe_inv, Units.continuous_val⟩ }
  letI : SecondCountableTopology ℂˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  let D : Type u := (Fin r → ℂˣ) × S.carrier
  letI : IsTopologicalGroup D := inferInstanceAs (IsTopologicalGroup ((Fin r → ℂˣ) × S.carrier))
  letI : T2Space D := inferInstanceAs (T2Space ((Fin r → ℂˣ) × S.carrier))
  letI : SecondCountableTopology D := inferInstanceAs (SecondCountableTopology ((Fin r → ℂˣ) × S.carrier))
  let A := AngularGroup ℂ r S.carrier
  let C := AngularGroup ℝ r P
  let E := (Fin r → ℂ) × S.model
  let X := (Fin r → ℝ) × V
  letI : ChartedSpace E A := angleAtlas (Fin r → ℂ) S.model S.carrier
  letI : ChartedSpace X C := angleAtlas (Fin r → ℝ) V P
  letI : LieGroup 𝓘(ℂ,E) ⊤ A := angleLieGroup ℂ (Fin r → ℂ) S.model S.carrier ⊤
  letI : LieGroup 𝓘(ℝ,X) ∞ C := angleLieGroup ℝ (Fin r → ℝ) V P ∞
  letI : ConnectedSpace A := inferInstanceAs (ConnectedSpace ((Fin r → ℂ) × S.carrier))
  letI : ConnectedSpace C := inferInstanceAs (ConnectedSpace ((Fin r → ℝ) × P))
  let e := exponentialHom r S.carrier
  let j : C →* D := realAngularHom r P
  obtain ⟨ce,oe,se,le⟩ := exponentialProperties r S.carrier
  letI : ConnectedSpace D := se.connectedSpace ce
  obtain ⟨ad,ld,ed,sd,d0,di⟩ := quotientCharts (A := A) (K := D) ℂ E ⊤ e ce oe se le
  letI : ChartedSpace E D := ad
  letI : LieGroup 𝓘(ℂ,E) ⊤ D := ld
  let L : Subgroup D := j.range
  let t : C →* L := j.rangeRestrict
  have onto : Function.Surjective t := by
    intro z
    obtain ⟨a,ha⟩ := z.property
    exact ⟨a,Subtype.ext ha⟩
  have cj : Continuous j := (show Continuous (fun x : (Fin r → ℂ) × S.carrier => expPoint x) from ce).comp (continuous_realPoint r P)
  have ct : Continuous t := cj.subtype_mk (fun a => show j a ∈ L from ⟨a,rfl⟩)
  have lt : HasSheets t := by
    intro a
    obtain ⟨U,hU,ha,hi⟩ := le (realPoint P (a.1.toAdd,a.2))
    refine ⟨realPoint P ⁻¹' U,hU.preimage (continuous_realPoint r P),ha,?_⟩
    intro b hb c hc he
    exact realPoint_injective P (hi hb hc (congrArg (fun y : L => y.val) he))
  have perT : Angular (fun z : (Fin r → ℝ) × P => t (Multiplicative.ofAdd z.1,z.2)) := by
    intro x y a he
    exact Subtype.ext (Prod.ext he rfl)
  obtain ⟨cl,clift⟩ := PeriodConstruction.realCoverOfAngles V
    (fun z : (Fin r → ℝ) × P => t (Multiplicative.ofAdd z.1,z.2))
    (map_one t) (fun x y a b => map_mul t (Multiplicative.ofAdd x,a) (Multiplicative.ofAdd y,b))
    perT onto ct lt
  letI : CompactSpace L := cl
  letI : ConnectedSpace L := onto.connectedSpace ct
  have ot : IsOpenMap t := clift.2.2.2.2.2.1
  obtain ⟨al,ll,tl,sl,l0,li⟩ := quotientCharts (A := C) (K := L) ℝ X ∞ t ct ot onto lt
  letI : ChartedSpace X L := al
  letI : LieGroup 𝓘(ℝ,X) ∞ L := ll
  have incL : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ L.subtype := by
    apply smoothBySections sl L.subtype
    have cr := smoothAngularInclusion r S V P inc
    have h := (realSmooth ed).comp cr
    exact h
  have dj : differential X E L.subtype = realFormLinear r V := by
    apply inclusionDifferential r S V P inc dinc L l0 d0
    · intro z
      exact congrArg L.subtype (li z)
    · exact di
  have split : Function.Bijective (fun z : X × X =>
      differential X E L.subtype z.1 + Complex.I • differential X E L.subtype z.2) := by
    rw [dj]
    exact realFormSum r V form.direct
  have loops : OntoFundamentalGroup L := by
    have ret : ∃ R : D × unitInterval → D, Continuous R ∧
        (∀ z, R (z,0) = z) ∧
        (∀ z, (∀ i, ‖((R (z,1)).1 i : ℂ)‖ = 1) ∧ (R (z,1)).2 ∈ P) ∧
        ∀ s, R (1,s) = 1 := by
      obtain ⟨R,_,hR⟩ := realized.2.2.2.2
      have h0 := (hR r).1
      refine ⟨productHomotopy r R,(productHomotopy r R).continuous,h0.1,?_,?_⟩
      · intro z
        exact h0.2.1 z
      · intro s
        exact h0.2.2 1 ((unitTorus r).prod P).one_mem s

    obtain ⟨R,cR,hR⟩ := ret
    have fix (s : unitInterval) : R ((1 : D),s) = 1 := hR.2.2 s
    intro c hc c0 c1 _
    have mem (s : unitInterval) : R (c s,1) ∈ L := by
      have ht := hR.2.1 (c s)
      obtain ⟨a,ha⟩ := unitPoint P _ ht.1 ht.2
      exact ⟨(Multiplicative.ofAdd a.1,a.2),ha⟩
    let d : unitInterval → L := fun s => ⟨R (c s,1),mem s⟩
    have cd : Continuous d := (cR.comp (hc.prodMk continuous_const)).subtype_mk _
    let w := fun z : unitInterval × unitInterval => R (c z.2,z.1)
    refine ⟨d,cd,Subtype.ext ?_,Subtype.ext ?_,w,
      cR.comp ((hc.comp continuous_snd).prodMk continuous_fst),?_,
      fun t => hR.1 (c t),fun _ => rfl,?_,?_⟩
    · change R (c 0,1) = 1
      rw [c0,fix]
    · change R (c 1,1) = 1
      rw [c1,fix]
    · intro z
      rw [connectedComponent_eq_univ]
      exact Set.mem_univ _
    · intro s
      change R (c 0,s) = 1
      rw [c0,fix]
    · intro s
      change R (c 1,s) = 1
      rw [c1,fix]
  let k' : C →* H := {
    toFun := fun a => k (a.1.toAdd,a.2)
    map_one' := k0
    map_mul' := fun a b => km _ _ _ _ }
  obtain ⟨u,hu⟩ := descendHom t onto k' (by
    intro a ha
    have e₁ : expVector (imaginary a.1.toAdd) = 1 :=
      congrArg (fun x : L => x.val.1) ha
    have e₂ : a.2 = 1 := Subtype.ext (congrArg (fun x : L => x.val.2) ha)
    change k (a.1.toAdd,a.2) = 1
    rw [e₂]
    exact (per a.1.toAdd 0 1 (by rw [e₁,imaginary_zero,expVector_zero])).trans k0)
  have su : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,F) ∞ u := by
    apply smoothBySections sl u
    have eq : (u ∘ t) = k' := funext hu
    rw [eq]
    dsimp only [X]
    rw [modelWithCornersSelf_prod]
    exact hk
  obtain ⟨g,⟨cg,eg⟩,unique⟩ := extensionOnProduct L incL split loops F H u su
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · have h := cg.comp ed
    dsimp only [E] at h
    rw [modelWithCornersSelf_prod] at h
    exact h
  · rintro ⟨x,a⟩
    exact (DFunLike.congr_fun eg (t (Multiplicative.ofAdd x,a))).trans (hu _)
  · rintro b ⟨cb,eb⟩
    apply unique
    refine ⟨smoothBySections sd b ?_,?_⟩
    · dsimp only [E]
      rw [modelWithCornersSelf_prod]
      exact cb
    · apply DFunLike.ext
      intro l
      obtain ⟨a,rfl⟩ := onto l
      exact (eb (a.1.toAdd,a.2)).trans (hu a).symm

/-- A period presentation yields the universal property, independently
of the choice of a covering used to construct the compact subgroup. -/
theorem universal_of_torus (G : ComplexManifold.{u}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] (h : TorusPresentation G univ) :
    CompactComplexification G := by
  classical
  obtain ⟨K,gk,tk,topk,sep,ck,r,S,gs,ls,cs,V,P,atlas,lp,p,factor,cover,
    i,F,inj,_,compat,hol,F₀,Fm,ker⟩ := PeriodConstruction.compact_of_torus G univ h
  letI : Group K := gk
  letI : TopologicalSpace K := tk
  letI : IsTopologicalGroup K := topk
  letI : T2Space K := sep
  letI : CompactSpace K := ck
  letI : Group S.carrier := gs
  letI : LieGroup 𝓘(ℂ,S.model) ⊤ S.carrier := ls
  letI : ConnectedSpace S.carrier := cs
  letI : IsTopologicalGroup S.carrier := groupTopology S
  letI : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model
  letI : ChartedSpace V P := atlas
  letI : LieGroup 𝓘(ℝ,V) ∞ P := lp
  have factor' := factor
  obtain ⟨_,⟨_,_,realized,_⟩,inc,_⟩ := factor'
  letI : CompactSpace P := realized.1
  obtain ⟨p₀,pm,per,onto,cp,opn,loc,_⟩ := cover
  obtain ⟨q,fin,cent,eq⟩ := coverOfPeriods P p p₀ per cp loc F F₀ Fm ker (holomorphicSheets hol)
  let X := (Fin r → ℝ) × V
  let C := AngularGroup ℝ r P
  letI : ChartedSpace X C := angleAtlas (Fin r → ℝ) V P
  letI : LieGroup 𝓘(ℝ,X) ∞ C := angleLieGroup ℝ (Fin r → ℝ) V P ∞
  let t : C →* K := {
    toFun := fun a => p (a.1.toAdd,a.2)
    map_one' := p₀
    map_mul' := fun x y => pm _ _ _ _ }
  obtain ⟨ak,lk,st,sk,_,_⟩ := quotientCharts (A := C) (K := K) ℝ X ∞ t (show Continuous t from cp) (show IsOpenMap t from opn) (show Function.Surjective t from onto) (show HasSheets t from loc)
  letI : ChartedSpace X K := ak
  letI : LieGroup 𝓘(ℝ,X) ∞ K := lk
  have eqF (z : (Fin r → ℂ) × S.carrier) : q (expPoint z) = F z := congrFun eq z
  have ci : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ i := by
    apply smoothBySections sk i
    let E := (Fin r → ℂ) × S.model
    let A := AngularGroup ℂ r S.carrier
    letI : ChartedSpace E A := angleAtlas (Fin r → ℂ) S.model S.carrier
    have cf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,G.model) ⊤
        (fun a : A => F (a.1.toAdd,a.2)) := by
      dsimp only [E]
      rw [modelWithCornersSelf_prod]
      exact hol.2.1
    have cr := smoothAngularInclusion r S V P inc
    have he : (i ∘ t) = fun a : C => F (realPoint P (a.1.toAdd,a.2)) :=
      funext fun a => (compat _).symm
    rw [he]
    have h := (realSmooth cf).comp cr
    exact h
  have surj : Function.Surjective F := by
    intro y
    have hy : y ∈ Set.range F := by rw [hol.1]; exact Set.mem_univ _
    exact hy
  have sq : Function.Surjective q := by
    intro y
    obtain ⟨z,rfl⟩ := surj y
    exact ⟨expPoint z,eqF z⟩
  refine ⟨X,K,inferInstance,inferInstance,inferInstance,gk,tk,topk,sep,ck,ak,
    inferInstance,lk,i,ci,?_⟩
  intro R H nr sr fr gh th sh sc ch changes mulH invH k hk
  let c := fun y : H => chartAt R y
  have mc : ∀ y, y ∈ (c y).source := fun y => mem_chart_source R y
  have hMul := fun x => contMDiffAt_iff.mp (mulH x)
  have hInv := fun x => contMDiffAt_iff.mp (invH x)
  have hK := fun x => contMDiffAt_iff.mp (hk x)
  letI : ChartedSpace R H := selectedCharts R c mc
  letI : IsManifold 𝓘(ℂ,R) ⊤ H := selectedManifold c mc changes
  letI : LieGroup 𝓘(ℂ,R) ⊤ H := {
    contMDiff_mul := by intro x; apply contMDiffAt_iff.mpr; exact hMul x
    contMDiff_inv := by intro x; apply contMDiffAt_iff.mpr; exact hInv x }
  have hk' : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,R) ∞ k := by
    intro x
    apply contMDiffAt_iff.mpr
    exact hK x
  let a := fun z : (Fin r → ℝ) × P => k (p z)
  have ca : ContMDiff ((𝓘(ℝ,Fin r → ℝ)).prod (𝓘(ℝ,V))) 𝓘(ℝ,R) ∞ a := by
    have h' := hk'.comp st
    dsimp only [X] at h'
    rw [modelWithCornersSelf_prod] at h'
    exact h'
  have am : ProductLaw a := fun x y s t => (congrArg k (pm x y s t)).trans (map_mul k _ _)
  have aa : Angular a := fun x y b he => congrArg k (per x y b he)
  obtain ⟨v,⟨cv,ev⟩,uv⟩ := angularExtension r S V P factor R H a
    ((congrArg k p₀).trans (map_one k)) am aa ca
  have kill (z : (Fin r → ℂˣ) × S.carrier) (hz : q z = 1) : v z = 1 := by
    have hz' : q (expPoint (logPoint z)) = 1 := by rw [exp_logPoint]; exact hz
    obtain ⟨b,hb⟩ := periodsAreReal P realized.2.2.2.1 q fin cent (logPoint z) hz'
    have eb : expPoint (realPoint P b) = z := (congrArg expPoint hb).trans (exp_logPoint z)
    have pb : p b = 1 := by
      apply inj
      rw [map_one,← compat,← eqF,eb,hz]
    exact (congrArg v eb.symm).trans ((ev b).trans ((congrArg k pb).trans (map_one k)))
  obtain ⟨g,eg⟩ := descendHom q sq v kill
  have cg : ContMDiff 𝓘(ℂ,G.model) 𝓘(ℂ,R) ⊤ g := by
    intro y
    obtain ⟨z,rfl⟩ := surj y
    obtain ⟨b,hb,_,right⟩ := hol.2.2 z
    apply ((cv _).comp _ hb).congr_of_eventuallyEq
    filter_upwards [right] with w hw
    change g w = v (expPoint (b w))
    rw [← eg,eqF,hw]
  have gi : g.comp i = k := by
    apply DFunLike.ext
    intro y
    obtain ⟨b,rfl⟩ := onto y
    change g (i (p b)) = k (p b)
    rw [← compat,← eqF,eg]
    exact ev b
  refine ⟨g,⟨?_,gi⟩,?_⟩
  · have hG := fun x => contMDiffAt_iff.mp (cg x)
    letI : ChartedSpace R H := ch
    intro x
    apply contMDiffAt_iff.mpr
    exact hG x
  rintro b ⟨cb,bi⟩
  have cb' : ContMDiff 𝓘(ℂ,G.model) 𝓘(ℂ,R) ⊤ b := by
    have hB := (letI : ChartedSpace R H := ch; fun x => contMDiffAt_iff.mp (cb x))
    intro x
    apply contMDiffAt_iff.mpr
    exact hB x
  have bv : b.comp q = v := by
    apply uv
    constructor
    · change ContMDiff _ _ _ (fun z => b (q (expPoint z)))
      simp only [eqF]
      exact cb'.comp hol.2.1
    · intro z
      change b (q (expPoint (realPoint P z))) = k (p z)
      rw [eqF,compat]
      exact DFunLike.congr_fun bi (p z)
  apply DFunLike.ext
  intro y
  obtain ⟨z,rfl⟩ := sq y
  exact (DFunLike.congr_fun bv z).trans (eg z).symm

/-- Comparison with the universal complexification. The real central
cover is obtained from the compact group theorem. Its finite kernel is
embedded in the complex product. Smooth local inverses of the real
cover justify descent of the map into the new complex quotient. -/
theorem torus_of_universal (G : ComplexManifold.{u}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] [ConnectedSpace G.carrier]
    (h : CompactComplexification G) : TorusPresentation G univ := by
  classical
  obtain ⟨E,K,nE,sE,fE,gK,tK,topK,sepK,compactK,cK,mK,lK,i,ci⟩ := h
  letI : NormedAddCommGroup E := nE
  letI : NormedSpace ℝ E := sE
  letI : FiniteDimensional ℝ E := fE
  letI : Group K := gK
  letI : TopologicalSpace K := tK
  letI : IsTopologicalGroup K := topK
  letI : T2Space K := sepK
  letI : CompactSpace K := compactK
  letI : ChartedSpace E K := cK
  letI : IsManifold 𝓘(ℝ,E) ∞ K := mK
  letI : LieGroup 𝓘(ℝ,E) ∞ K := lK
  letI : IsTopologicalGroup G.carrier := groupTopology G
  obtain ⟨conn,r,S,gs,ls,cs,_,ss,B,V,P,hB,form,realized,_,atlas,lp,inc,dinc,_,
    π,smoothπ,finiteπ,centralπ⟩ := compactGroupCentralCover E K G i ci
  letI : ConnectedSpace K := conn
  letI : Group S.carrier := gs
  letI : LieGroup 𝓘(ℂ,S.model) ⊤ S.carrier := ls
  letI : ConnectedSpace S.carrier := cs
  letI : IsTopologicalGroup S.carrier := groupTopology S
  letI : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model
  letI : CompleteSpace S.model := FiniteDimensional.completeSpace ℂ S.model
  letI : LieGroup 𝓘(ℂ,S.model) ∞ S.carrier := inferInstance
  letI : CompactSpace P := realized.1
  letI : ChartedSpace V P := atlas
  letI : LieGroup 𝓘(ℝ,V) ∞ P := lp
  have factor : CompactFactor S V P := ⟨ss,⟨B,form,realized,hB⟩,inc,dinc⟩
  letI : IsTopologicalGroup ℂˣ := {
    continuous_inv := Units.continuous_iff.2 ⟨Units.continuous_coe_inv, Units.continuous_val⟩ }
  letI : SecondCountableTopology ℂˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  let D : Type u := (Fin r → ℂˣ) × S.carrier
  letI : IsTopologicalGroup D := inferInstanceAs (IsTopologicalGroup ((Fin r → ℂˣ) × S.carrier))
  letI : T2Space D := inferInstanceAs (T2Space ((Fin r → ℂˣ) × S.carrier))
  letI : SecondCountableTopology D := inferInstanceAs (SecondCountableTopology ((Fin r → ℂˣ) × S.carrier))
  let C := AngularGroup ℝ r P
  let A := AngularGroup ℂ r S.carrier
  let X := (Fin r → ℝ) × V
  let Y := (Fin r → ℂ) × S.model
  letI : ChartedSpace X C := angleAtlas (Fin r → ℝ) V P
  letI : ChartedSpace Y A := angleAtlas (Fin r → ℂ) S.model S.carrier
  letI : LieGroup 𝓘(ℝ,X) ∞ C := angleLieGroup ℝ (Fin r → ℝ) V P ∞
  letI : LieGroup 𝓘(ℂ,Y) ⊤ A := angleLieGroup ℂ (Fin r → ℂ) S.model S.carrier ⊤
  -- Use the actual compact torus occurring in the central covering.
  let T := (fun {U : Type} [Group U] (_ : U × P →* K) => U) π
  let τ : T × P →* D := {
    toFun := fun z => (fun j => (z.1 j : ℂˣ),z.2.val)
    map_one' := Prod.ext (funext fun _ => Units.ext rfl) rfl
    map_mul' := fun _ _ => Prod.ext (funext fun _ => Units.ext rfl) rfl }
  have injτ : Function.Injective τ := by
    intro x y he
    refine Prod.ext (funext fun j => ?_) (Subtype.ext (congrArg Prod.snd he))
    exact Subtype.ext (congrFun (congrArg Prod.fst he) j)
  let j := realAngularHom r P
  have unitExp (a : C) (i : Fin r) :
      ‖(expVector (imaginary a.1.toAdd) i : ℂ)‖ = 1 := by
    change ‖Complex.exp (imaginary a.1.toAdd i)‖ = 1
    rw [Complex.norm_exp,imaginary_re,Real.exp_zero]
  let θ : C → T × P := fun a =>
    (fun i => ⟨expVector (imaginary a.1.toAdd) i,unitExp a i⟩,a.2)
  have θeq (a : C) : τ (θ a) = j a := rfl
  have surjθ : Function.Surjective θ := by
    intro z
    have unit (b : Fin r) : ‖((τ z).1 b : ℂ)‖ = 1 := (z.1 b).property
    obtain ⟨a,ha⟩ := unitPoint P (τ z) unit z.2.property
    refine ⟨(Multiplicative.ofAdd a.1,a.2),injτ ?_⟩
    rw [θeq]
    exact ha
  have surjπ : Function.Surjective π := finiteπ.onto
  have finπ : (π.ker : Set (T × P)).Finite := by
    letI : Finite π.ker := finiteπ.finite
    exact Set.toFinite _
  let Z := π.ker.map τ
  have finZ : (Z : Set D).Finite := finπ.image τ
  have centZ : Z ≤ Subgroup.center D := by
    rintro z ⟨x,hx,rfl⟩
    exact centralπ x hx
  letI : Z.Normal := {
    conj_mem := by
      intro z hz g
      rw [Subgroup.mem_center_iff.mp (centZ hz) g,mul_assoc,mul_inv_cancel,mul_one]
      exact hz }
  let Q := D ⧸ Z
  let q := QuotientGroup.mk' Z
  have oq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  have kerq : q.ker = Z := by
    ext z
    exact (QuotientGroup.eq_one_iff (N := Z) z)
  letI : IsClosed (Z : Set D) := finZ.isClosed
  letI : T2Space Q := inferInstanceAs (T2Space (D ⧸ Z))
  letI : SecondCountableTopology Q := inferInstanceAs (SecondCountableTopology (D ⧸ Z))
  letI : IsTopologicalGroup Q := inferInstanceAs (IsTopologicalGroup (D ⧸ Z))
  let e := exponentialHom r S.carrier
  obtain ⟨ce,oe,se,le⟩ := exponentialProperties r S.carrier
  have sq : HasSheets q := finiteKernelSheets q (by rw [kerq]; exact finZ)
  let w := q.comp e
  have cw : Continuous w := oq.continuous.comp ce
  have ow : IsOpenMap w := oq.isOpenMap.comp oe
  have sw : Function.Surjective w := oq.surjective.comp se
  have lw : HasSheets w := composeSheets (p := ⇑e) (q := ⇑q) ce le sq
  obtain ⟨aq,lq,dw,secq,_,_⟩ := quotientCharts (A := A) (K := Q) ℂ Y ⊤ w cw ow sw lw
  letI : ChartedSpace Y Q := aq
  letI : LieGroup 𝓘(ℂ,Y) ⊤ Q := lq
  let p : C →* K := {
    toFun := fun a => π (θ a)
    map_one' := by
      have hh : θ 1 = 1 := injτ (by rw [θeq,map_one,map_one])
      rw [hh,map_one]
    map_mul' := by
      intro a b
      have hh : θ (a*b) = θ a * θ b := injτ (by rw [θeq,map_mul,map_mul,θeq,θeq])
      rw [hh,map_mul] }
  have sp : Function.Surjective p := surjπ.comp surjθ
  have cp' : ContMDiff ((𝓘(ℝ,Fin r → ℝ)).prod (𝓘(ℝ,V))) 𝓘(ℝ,E) ∞
      (fun a : (Fin r → ℝ) × P => p (Multiplicative.ofAdd a.1,a.2)) := by
    -- The central-cover theorem parametrizes each circle in turns.
    -- The angular covering used here is parametrized in radians.
    let scale : ℝ := (2 * Real.pi)⁻¹
    let I := (𝓘(ℝ,Fin r → ℝ)).prod (𝓘(ℝ,V))
    have cscale : ContDiff ℝ ∞ (fun x : Fin r → ℝ => scale • x) :=
      (scale • ContinuousLinearMap.id ℝ (Fin r → ℝ)).contDiff
    have cm : ContMDiff 𝓘(ℝ,Fin r → ℝ) 𝓘(ℝ,Fin r → ℝ) ∞
        (fun x : Fin r → ℝ => scale • x) :=
      fun _ => contMDiffAt_iff_contDiffAt.mpr cscale.contDiffAt
    have hf : ContMDiff I 𝓘(ℝ,Fin r → ℝ) ∞ (@Prod.fst (Fin r → ℝ) P) :=
      contMDiff_fst
    have hs : ContMDiff I 𝓘(ℝ,V) ∞ (@Prod.snd (Fin r → ℝ) P) := contMDiff_snd
    have h := (smoothπ 1).comp ((cm.comp hf).prodMk hs)
    simp only [Function.comp_def,one_mul] at h
    have transfer {f g : (Fin r → ℝ) × P → K}
        (cf : ContMDiff I 𝓘(ℝ,E) ∞ f) (e : ∀ a, g a = f a) :
        ContMDiff I 𝓘(ℝ,E) ∞ g := by
      rw [funext e]
      exact cf
    refine transfer h ?_
    intro a
    change π (θ (Multiplicative.ofAdd a.1,a.2)) = π _
    apply congrArg π
    apply injτ
    rw [θeq]
    refine Prod.ext (funext fun i => ?_) rfl
    apply Units.ext
    change Complex.exp ((a.1 i : ℂ) * Complex.I) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((scale * a.1 i : ℝ) : ℂ))
    apply congrArg Complex.exp
    have cancel : 2 * Real.pi * (scale * a.1 i) = a.1 i := by
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      rw [← mul_assoc,show 2 * Real.pi * scale = 1 from mul_inv_cancel₀ hpi,one_mul]
    calc
      _ = ((2 * Real.pi * (scale * a.1 i) : ℝ) : ℂ) * Complex.I := by rw [cancel]
      _ = _ := by push_cast; ring
  have cp : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ p := by
    dsimp only [X]
    rw [modelWithCornersSelf_prod]
    exact cp'
  have per : Angular (fun a : (Fin r → ℝ) × P => p (Multiplicative.ofAdd a.1,a.2)) := by
    intro x y a he
    apply congrArg π
    apply injτ
    rw [θeq,θeq]
    exact Prod.ext he rfl
  have equivker (a : C) : q (j a) = 1 ↔ p a = 1 := by
    constructor
    · intro hq
      have hZ : j a ∈ Z := (QuotientGroup.eq_one_iff _).mp hq
      obtain ⟨z,hz,ez⟩ := hZ
      have he : z = θ a := injτ (ez.trans (θeq a).symm)
      subst z
      exact hz
    · intro hp
      apply (QuotientGroup.eq_one_iff _).mpr
      exact ⟨θ a,hp,θeq a⟩
  have locp : HasSheets p := by
    have lj : HasSheets (q.comp j) := by
      intro a
      obtain ⟨U,hU,ha,hinj⟩ := lw (realPoint P (a.1.toAdd,a.2))
      refine ⟨realPoint P ⁻¹' U,hU.preimage (continuous_realPoint r P),ha,?_⟩
      intro b hb c hc he
      exact realPoint_injective P (hinj hb hc he)
    intro a
    obtain ⟨U,hU,ha,hi⟩ := lj a
    refine ⟨U,hU,ha,?_⟩
    intro b hb c hc hbc
    apply hi hb hc
    have h := (equivker (b⁻¹*c)).mpr (by rw [map_mul,map_inv,hbc,inv_mul_cancel])
    rw [map_mul,map_inv,map_mul,map_inv] at h
    exact inv_mul_eq_one.mp h
  obtain ⟨_,cover⟩ := PeriodConstruction.realCoverOfAngles V
    (fun a : (Fin r → ℝ) × P => p (Multiplicative.ofAdd a.1,a.2)) (map_one p)
    (fun x y a b => map_mul p (Multiplicative.ofAdd x,a) (Multiplicative.ofAdd y,b))
    per sp cp.continuous locp
  have op : IsOpenMap p := cover.2.2.2.2.2.1
  have secp : SmoothSections ℝ X E ∞ p := smoothCoverSections p cp op sp locp
  obtain ⟨ι,hι⟩ := descendHom p sp (q.comp j) (fun a ha => (equivker a).mpr ha)
  have sι : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Y) ∞ ι := by
    apply smoothBySections secp ι
    have eq : (ι ∘ p) = q.comp j := funext hι
    rw [eq]
    have cr := smoothAngularInclusion r S V P inc
    have h := (realSmooth dw).comp cr
    exact h
  have sι' := sι
  rw [realFromComplex_eq Y] at sι'
  obtain ⟨φ,⟨cφ,φi⟩,_⟩ := ci.2 Y Q (chartChanges ℂ Y Q ⊤)
    (contMDiff_mul _ _) (contMDiff_inv _ _) ι sι'
  let k := fun a : (Fin r → ℝ) × P => i (p (Multiplicative.ofAdd a.1,a.2))
  have k0 : k (0,1) = 1 := (congrArg i (map_one p)).trans (map_one i)
  have km : ProductLaw k := by
    intro x y a b
    exact map_mul (i.comp p) (Multiplicative.ofAdd x,a) (Multiplicative.ofAdd y,b)
  have kp : Angular k := fun x y a he => congrArg i (per x y a he)
  have ck : ContMDiff ((𝓘(ℝ,Fin r → ℝ)).prod (𝓘(ℝ,V))) 𝓘(ℝ,G.model) ∞ k := ci.1.comp cp'
  obtain ⟨f,⟨cf,ef⟩,_⟩ := angularExtension r S V P factor G.model G.carrier k k0 km kp ck
  have fj (a : C) : f (j a) = i (p a) := ef (a.1.toAdd,a.2)
  have kill (z : D) (hz : q z = 1) : f z = 1 := by
    have hz' : z ∈ Z := (QuotientGroup.eq_one_iff _).mp hz
    obtain ⟨x,hx,rfl⟩ := hz'
    obtain ⟨a,rfl⟩ := surjθ x
    rw [θeq,fj,show p a = 1 from hx,map_one]
  obtain ⟨g,eg⟩ := descendHom q oq.surjective f kill
  have cg : ContMDiff 𝓘(ℂ,Y) 𝓘(ℂ,G.model) ⊤ g := by
    apply smoothBySections secq g
    have eq : (g ∘ w) = fun a : A => f (e a) := funext fun a => eg _
    rw [eq]
    dsimp only [Y]
    rw [modelWithCornersSelf_prod]
    exact cf
  have gi : g.comp ι = i := by
    apply DFunLike.ext
    intro y
    obtain ⟨a,rfl⟩ := sp y
    change g (ι (p a)) = i (p a)
    rw [hι]
    exact (eg _).trans (fj a)
  have gφ : g.comp φ = MonoidHom.id G.carrier := by
    obtain ⟨u,_,uniq⟩ := ci.2 G.model G.carrier (chartChanges ℂ G.model G.carrier ⊤)
      (contMDiff_mul _ _) (contMDiff_inv _ _) i ci.1
    have a : (g.comp φ).comp i = i := by
      change g.comp (φ.comp i) = i
      rw [φi,gi]
    have b : (MonoidHom.id G.carrier).comp i = i := rfl
    exact (uniq _ ⟨cg.comp cφ,a⟩).trans (uniq _ ⟨contMDiff_id,b⟩).symm
  have φf : φ.comp f = q := by
    let b := fun a : (Fin r → ℝ) × P => q (expPoint (realPoint P a))
    have b0 : b (0,1) = 1 := map_one (q.comp j)
    have bm : ProductLaw b := fun x y s t =>
      map_mul (q.comp j) (Multiplicative.ofAdd x,s) (Multiplicative.ofAdd y,t)
    have bp : Angular b := fun x y a he => congrArg q (Prod.ext he rfl)
    have cb : ContMDiff ((𝓘(ℝ,Fin r → ℝ)).prod (𝓘(ℝ,V))) 𝓘(ℝ,Y) ∞ b := by
      have h' := sι.comp cp'
      have eq : (ι ∘ (fun a : (Fin r → ℝ) × P => p (Multiplicative.ofAdd a.1,a.2))) = b :=
        funext fun a => hι _
      rw [eq] at h'
      exact h'
    rw [realFromComplex_eq Y] at cb
    obtain ⟨u,_,uniq⟩ := angularExtension r S V P factor Y Q b b0 bm bp cb
    have e₁ : φ.comp f = u := by
      apply uniq
      refine ⟨cφ.comp cf,?_⟩
      intro a
      change φ (f (expPoint (realPoint P a))) = _
      rw [ef]
      exact (DFunLike.congr_fun φi _).trans (hι (Multiplicative.ofAdd a.1,a.2))
    have e₂ : q = u := by
      apply uniq
      refine ⟨?_,fun _ => rfl⟩
      have h' := dw
      dsimp only [Y] at h'
      rw [modelWithCornersSelf_prod] at h'
      exact h'
    exact e₁.trans e₂.symm
  have eqφ (z : D) : φ (f z) = q z := DFunLike.congr_fun φf z
  have eqg (z : G.carrier) : g (φ z) = z := DFunLike.congr_fun gφ z
  have kf : f.ker = Z := by
    rw [← kerq]
    ext z
    change f z = 1 ↔ q z = 1
    constructor
    · intro hz
      rw [← eqφ,hz,map_one]
    · exact kill z
  refine ⟨r,S,gs,ls,cs,ss,f,by rw [kf]; exact finZ,by rw [kf]; exact centZ,?_,cf,?_⟩
  · apply Set.eq_univ_of_forall
    intro y
    obtain ⟨a,ha⟩ := sw (φ y)
    refine ⟨(a.1.toAdd,a.2),?_⟩
    exact (eg (e a)).symm.trans ((congrArg g ha).trans (eqg y))
  · intro x
    let a : A := (Multiplicative.ofAdd x.1,x.2)
    obtain ⟨b,hb,hr⟩ := secq (w a)
    let d : Q → A := fun y => b y * (b (w a))⁻¹ * a
    have cd : ContMDiffAt 𝓘(ℂ,Y) 𝓘(ℂ,Y) ⊤ d (w a) :=
      (hb.mul contMDiffAt_const).mul contMDiffAt_const
    have da : d (w a) = a := by simp only [d,mul_inv_cancel,one_mul]
    have rd : ∀ᶠ y in 𝓝 (w a), w (d y) = y := by
      filter_upwards [hr] with y hy
      have hw : w (b y) = y := hy
      have hw' : w (b (w a)) = w a := hr.self_of_nhds
      simp only [d,map_mul,map_inv,hw,hw',mul_assoc,inv_mul_cancel,mul_one]
    have ld' : ∀ᶠ z in 𝓝 a, d (w z) = z := by
      obtain ⟨U,hU,ha,hi⟩ := lw a
      have tb : Tendsto (d ∘ w) (𝓝 a) (𝓝 a) := by
        have h' : Tendsto (d ∘ w) (𝓝 a) (𝓝 (d (w a))) :=
          cd.continuousAt.tendsto.comp (cw.tendsto a)
        rw [da] at h'
        exact h'
      filter_upwards [tb (hU.mem_nhds ha),hU.mem_nhds ha,
        (cw.tendsto a).eventually rd] with z hz hz' he
      exact hi hz hz' he
    let s := fun y : G.carrier => ((d (φ y)).1.toAdd,(d (φ y)).2)
    have eφ : φ (f (expPoint x)) = w a := eqφ _
    refine ⟨s,?_,?_,?_⟩
    · have hd : ContMDiffAt 𝓘(ℂ,Y) 𝓘(ℂ,Y) ⊤ d (φ (f (expPoint x))) := by rw [eφ]; exact cd
      have h' := hd.comp _ (cφ _)
      dsimp only [Y] at h'
      rw [modelWithCornersSelf_prod] at h'
      exact h'
    · change ∀ᶠ z in 𝓝 a, d (φ (f (e z))) = z
      filter_upwards [ld'] with z hz
      rw [eqφ]
      exact hz
    · have tφ : Tendsto φ (𝓝 (f (expPoint x))) (𝓝 (w a)) := by
        rw [← eφ]
        exact cφ.continuous.continuousAt
      filter_upwards [tφ.eventually rd] with y hy
      change f (e (d (φ y))) = y
      exact (eg _).symm.trans ((congrArg g hy).trans (eqg y))

/-- The equivalence in the connected clause of Definition 2.34. -/
theorem presentation_iff_universal (G : ComplexManifold.{u}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] [ConnectedSpace G.carrier] :
    TorusPresentation G univ ↔ CompactComplexification G :=
  ⟨universal_of_torus G,torus_of_universal G⟩

/-- The component group is the quotient by the actual identity component. -/
def FiniteComponentGroup (G : ComplexManifold.{u}) [Group G.carrier] : Prop :=
  ∃ N : Subgroup G.carrier, (N : Set G.carrier) = connectedComponent (1 : G.carrier) ∧
    N.Normal ∧ Finite (G.carrier ⧸ N)

private theorem finite_of_connected (G : ComplexManifold.{u}) [Group G.carrier]
    [ConnectedSpace G.carrier] : FiniteComponentGroup G := by
  let N : Subgroup G.carrier := ⊤
  have sub : Subsingleton (G.carrier ⧸ N) := by
    have h (x : G.carrier) : (QuotientGroup.mk x : G.carrier ⧸ N) = 1 := by
      rw [QuotientGroup.eq_one_iff]
      exact Subgroup.mem_top _
    constructor
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    exact (h a).trans (h b).symm
  letI : Subsingleton (G.carrier ⧸ N) := sub
  refine ⟨N,?_,?_,inferInstance⟩
  · change univ = connectedComponent (1 : G.carrier)
    rw [connectedComponent_eq_univ]
  · dsimp only [N]
    infer_instance

end Reductive

/-- Li–Sheng, Definition 2.34. The open identity component is a finite
central quotient of a complex torus times a connected semisimple complex
Lie group, and the group of components is finite. -/
def IsReductiveComplexGroup (G : ComplexManifold.{u}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] : Prop :=
  Reductive.TorusPresentation G (connectedComponent (1 : G.carrier)) ∧
    Reductive.FiniteComponentGroup G

/-- The period presentation for the identity component. -/
theorem isReductiveComplexGroup_iff_periods (G : ComplexManifold.{u})
    [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] :
    IsReductiveComplexGroup G ↔
      Reductive.PeriodConstruction.CompactComplexification G (connectedComponent (1 : G.carrier)) ∧
      Reductive.FiniteComponentGroup G :=
  and_congr (Reductive.PeriodConstruction.presentation_iff_complexification G _) Iff.rfl

/-- For a connected group the finite-component condition is automatic. -/
theorem isReductiveComplexGroup_iff_torus_of_connected (G : ComplexManifold.{u})
    [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] [ConnectedSpace G.carrier] :
    IsReductiveComplexGroup G ↔ Reductive.TorusPresentation G univ := by
  unfold IsReductiveComplexGroup
  rw [connectedComponent_eq_univ]
  exact ⟨fun h => h.1,fun h => ⟨h,Reductive.finite_of_connected G⟩⟩

/-- Li–Sheng, Definition 2.34. For a connected complex Lie group,
reductivity is equivalent to being the universal complexification of
a compact real Lie group. -/
theorem isReductiveComplexGroup_iff_complexification_of_connected
    (G : ComplexManifold.{u}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] [ConnectedSpace G.carrier] :
    IsReductiveComplexGroup G ↔ Reductive.CompactComplexification G :=
  (isReductiveComplexGroup_iff_torus_of_connected G).trans
    (Reductive.presentation_iff_universal G)

end ComplexFiberBundle.Algebra.LieAlgebras
end
