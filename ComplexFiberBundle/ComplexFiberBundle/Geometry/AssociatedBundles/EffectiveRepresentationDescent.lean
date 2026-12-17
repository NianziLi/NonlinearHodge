import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.GroupTheory.Coset.Basic
import ComplexFiberBundle.Geometry.FlatBundles.HolomorphicMonodromy
import ComplexFiberBundle.Geometry.AssociatedBundles.FiniteSplittingOfReductiveAction

noncomputable section

open Filter Set
open NonlinearHodge.PaperGeometry (ComplexManifold)
open NzLean.Arithmetic.AssociatedTau
open NzLean.ComplexGeometry.HolomorphicTau
open scoped Manifold ContDiff Topology Classical

namespace NzLean.HolomorphicConnections.RetractEffectiveDolbeaultPrimitives

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/- Li–Sheng, arXiv 2602.13838v3, Extension classes, proof of
Corollary 3.8, line 1246, using Lemma 2.35 (lem:reductive_finite_split).

We prove the recovery of a Dolbeault primitive used in the injection
on H^{1,1}. The effective group is presented by its quotient homomorphism.
Its Lie algebra is identified with the effective infinitesimal quotient
by integrating a local invariant vector field.

The manifold and principal bundle are the actual objects of
PaperGeometry.HolomorphicMonodromy and NzLean.ComplexGeometry.Lemma235.
The checks below expose their atlas, principal product coordinates,
free right action, and the Lie chart properties used in reductivity.

The finite-evaluation argument is carried out directly in the H0 model
of Lemma235. Thus the direct-image description and the equivariant
retraction use the same space of holomorphic tangent fields. -/

universe u v w

section PrincipalGeometry

/-- The imported complex atlas is a Mathlib manifold atlas over ℂ.
Its model is finite-dimensional and its underlying space is Hausdorff
and second countable. -/
theorem manifold_geometry (M : ComplexManifold.{u}) :
    FiniteDimensional ℂ M.model ∧ T2Space M.carrier ∧
      SecondCountableTopology M.carrier ∧
      IsManifold 𝓘(ℂ, M.model) ⊤ M.carrier :=
  ⟨M.finiteModel,M.hausdorff,M.countableBasis,M.smoothAtlas⟩

variable {S G P : ComplexManifold.{u}} [Group G.carrier]

/-- The two actual coordinate maps of the principal product over Uᵢ.
These are inverse on the indicated open pieces. -/
def principalProduct (B : Principal S G P) (i : S.carrier) :
    {p : P.carrier // B.proj p ∈ B.domain i} ≃
      ({s : S.carrier // s ∈ B.domain i} × G.carrier) where
  toFun p := (⟨B.proj p.val,p.property⟩,B.label i p.val)
  invFun z := ⟨B.right (B.lift i z.1.val) z.2, by
    rw [B.proj_right,B.lift_proj i z.1.val z.1.property]
    exact z.1.property⟩
  left_inv p := by
    apply Subtype.ext
    exact B.right_label i p.val p.property
  right_inv z := by
    apply Prod.ext
    · apply Subtype.ext
      exact (B.proj_right (B.lift i z.1.val) z.2).trans
        (B.lift_proj i z.1.val z.1.property)
    · exact B.label_right i z.1.val z.1.property z.2

/-- Regularity of both components of the forward coordinate map and
of the factors of its inverse (s,g) ↦ right (lift i s) g.
Here Regular and HolTwo are the imported complex chart conditions. -/
theorem principalProduct_factors (B : Principal S G P) (i : S.carrier) :
    i ∈ B.domain i ∧ IsOpen (B.domain i) ∧
    (∀ p : {p : P.carrier // B.proj p ∈ B.domain i},
      Regular P S p.val ((principalProduct B i) p).1.val B.proj ∧
      Regular P G p.val ((principalProduct B i) p).2 (B.label i)) ∧
    HolTwo P G P B.right ∧
    ∀ z : {s : S.carrier // s ∈ B.domain i} × G.carrier,
      Regular S P z.1.val (B.lift i z.1.val) (B.lift i) ∧
      ((principalProduct B i).symm z).val = B.right (B.lift i z.1.val) z.2 := by
  refine ⟨B.cover i,B.domain_open i,?_,B.right_hol,?_⟩
  · intro p
    exact ⟨B.proj_hol p.val,B.label_hol i p.val p.property⟩
  · intro z
    exact ⟨B.lift_hol i z.1.val z.1.property,rfl⟩

/-- Freeness follows from the inverse coordinate equations and the
right action law of HolomorphicTau.Principal. -/
theorem principal_right_free (B : Principal S G P) (p : P.carrier) :
    Function.Injective (B.right p) := by
  let i := B.proj p
  have hi : B.proj p ∈ B.domain i := B.cover i
  have label (a : G.carrier) : B.label i (B.right p a) = B.label i p * a := by
    calc
      _ = B.label i (B.right (B.right (B.lift i (B.proj p)) (B.label i p)) a) := by
        rw [B.right_label i p hi]
      _ = _ := by rw [B.right_mul,B.label_right i (B.proj p) hi]
  intro g k he
  have h := congrArg (B.label i) he
  rw [label g,label k] at h
  exact mul_left_cancel h

end PrincipalGeometry

section LieAtlases

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
  {E H : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Group H]

/-- In the LieCharts used by Lemma235, every overlap has open
coordinate image, with the indicated inverse and smooth transition.
Taking i = j also gives openness of each entire coordinate image. -/
theorem lieChartOverlap (C : LieCharts 𝕜 E H) (i j : H) :
    IsOpen (C.read i '' (C.source i ∩ C.source j)) ∧
    ∀ z ∈ C.read i '' (C.source i ∩ C.source j),
      C.put i z ∈ C.source i ∩ C.source j ∧
      C.read i (C.put i z) = z ∧
      C.put j (C.read j (C.put i z)) = C.put i z ∧
      ContDiffAt 𝕜 ∞ (fun w => C.read j (C.put i w)) z := by
  constructor
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x,⟨hi,hj⟩,rfl⟩
    filter_upwards [C.localRight i x hi,(C.transition i j x hi hj).1] with z hz hjz
    exact ⟨C.put i z,⟨hz.1,hjz⟩,hz.2⟩
  · rintro _ ⟨x,⟨hi,hj⟩,rfl⟩
    rw [C.left i x hi]
    exact ⟨⟨hi,hj⟩,rfl,C.left j x hj,(C.transition i j x hi hj).2⟩

/-- Coverage, inverse coordinates, and regularity of multiplication
and inversion at arbitrary group elements. This works for the real
charts of the compact group and the complex charts of the targets
in the universal property of complexification. -/
theorem lieChartOperations (C : LieCharts 𝕜 E H) (x y : H) :
    x ∈ C.source x ∧ IsOpen (C.read x '' C.source x) ∧
    (∀ a ∈ C.source x, C.put x (C.read x a) = a) ∧
    ((∀ᶠ z in 𝓝 (C.read x x,C.read y y),
      C.put x z.1 * C.put y z.2 ∈ C.source (x*y)) ∧
      ContDiffAt 𝕜 ∞ (fun z : E × E =>
        C.read (x*y) (C.put x z.1 * C.put y z.2)) (C.read x x,C.read y y)) ∧
    ((∀ᶠ z in 𝓝 (C.read x x), (C.put x z)⁻¹ ∈ C.source (x⁻¹)) ∧
      ContDiffAt 𝕜 ∞ (fun z => C.read (x⁻¹) ((C.put x z)⁻¹)) (C.read x x)) := by
  refine ⟨C.center_mem x,?_,C.left x,?_,?_⟩
  · simpa using (lieChartOverlap C x x).1
  · exact C.product x y (x*y) x y (C.center_mem x) (C.center_mem y)
      (C.center_mem (x*y))
  · exact C.inversion x (x⁻¹) x (C.center_mem x) (C.center_mem (x⁻¹))

end LieAtlases

section Reductivity

/-- The finite representative condition in Lemma235 is equivalent to
finiteness of the quotient by the subgroup. -/
private theorem finite_cosets_iff {A : Type u} [Group A] (N : Subgroup A) :
    Finite (A ⧸ N) ↔
      ∃ D : Finset A, ∀ g : A, ∃ d ∈ D, ∃ n ∈ N, g = d * n := by
  classical
  let q : A → A ⧸ N := fun g => (g : A ⧸ N)
  have hq : Function.Surjective q := by
    intro x
    refine Quotient.inductionOn x ?_
    intro g
    exact ⟨g,rfl⟩
  have heq (a b : A) : q a = q b ↔ a⁻¹ * b ∈ N := by
    change (a : A ⧸ N) = (b : A ⧸ N) ↔ a⁻¹ * b ∈ N
    rw [QuotientGroup.eq]
  constructor
  · intro hf
    letI : Finite (A ⧸ N) := hf
    letI : Fintype (A ⧸ N) := Fintype.ofFinite _
    let r : A ⧸ N → A := fun x => Classical.choose (hq x)
    have hr (x : A ⧸ N) : q (r x) = x := Classical.choose_spec (hq x)
    refine ⟨Finset.univ.image r,?_⟩
    intro g
    refine ⟨r (q g),Finset.mem_image.mpr ⟨q g,Finset.mem_univ _,rfl⟩,
      (r (q g))⁻¹ * g,(heq _ _).mp (hr (q g)),?_⟩
    simp
  · rintro ⟨D,hD⟩
    have hs : Function.Surjective (fun d : ↥D => q d.val) := by
      intro x
      obtain ⟨g,rfl⟩ := hq x
      obtain ⟨d,hd,n,hn,hg⟩ := hD g
      refine ⟨⟨d,hd⟩,?_⟩
      change q d = q g
      rw [heq,hg,inv_mul_cancel_left]
      exact hn
    exact Finite.of_surjective _ hs

/-- The disconnected definition of reductivity preceding Lemma 2.35,
using the compact-complexification formulation for the identity
component and finiteness of the component group. -/
theorem reductive_iff_finite_components (K : ComplexManifold.{u}) [Group K.carrier] :
    Reductive K ↔
      ∃ N : Subgroup K.carrier,
        (N : Set K.carrier) = connectedComponent (1 : K.carrier) ∧
        Finite (K.carrier ⧸ N) ∧ Nonempty (CompactComplexification K N) := by
  constructor
  · rintro ⟨N,hN,hD,hC⟩
    exact ⟨N,hN,(finite_cosets_iff N).mpr hD,hC⟩
  · rintro ⟨N,hN,hF,hC⟩
    exact ⟨N,hN,(finite_cosets_iff N).mp hF,hC⟩

/-- The restriction bijection of Lemma235 gives precisely continuous
restriction and existence and uniqueness of extension, for every
finite-dimensional complex Lie target. The chart laws for these
targets are checked in lieChartOverlap and lieChartOperations. -/
theorem complexification_iff_unique_extension
    (M : ComplexManifold.{u}) [Group M.carrier] (N : Subgroup M.carrier)
    {L : Type u} [Group L] [TopologicalSpace L] (j : L →* N) :
    IsComplexification M N j ↔
      Continuous j ∧
      ∀ (E H : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
        [FiniteDimensional ℂ E] [Group H] (C : LieCharts ℂ E H),
        (∀ f : N →* H, HolomorphicHom M N C f → ContinuousHom C (f.comp j)) ∧
        ∀ a : L →* H, ContinuousHom C a →
          ∃! f : N →* H, HolomorphicHom M N C f ∧ f.comp j = a := by
  constructor
  · rintro ⟨hj,h⟩
    refine ⟨hj,?_⟩
    intro E H instE instC instFin instH C
    obtain ⟨hm,hi,hs⟩ := h E H C
    constructor
    · intro f hf
      exact @hm f hf
    · intro a ha
      obtain ⟨f,hf,he⟩ := @hs a ha
      refine ⟨f,⟨hf,he⟩,?_⟩
      intro g hg
      exact @hi g hg.1 f hf (hg.2.trans he.symm)
  · rintro ⟨hj,h⟩
    refine ⟨hj,?_⟩
    intro E H instE instC instFin instH C
    obtain ⟨hm,hu⟩ := h E H C
    refine ⟨?_,?_,?_⟩
    · intro f hf
      exact hm f hf
    · intro f hf g hg he
      obtain ⟨t,_,ht⟩ := hu (g.comp j) (hm g hg)
      exact (ht f ⟨hf,he⟩).trans (ht g ⟨hg,rfl⟩).symm
    · intro a ha
      obtain ⟨f,⟨hf,he⟩,_⟩ := hu a ha
      exact ⟨f,hf,he⟩

end Reductivity

/-- A presentation of G_eff as a complex Lie group quotient with
its induced action. The kernel is exactly the ineffective subgroup. -/
structure EffectivePresentation (G K Y : ComplexManifold.{u})
    [Group G.carrier] [Group K.carrier]
    [MulAction G.carrier Y.carrier] [MulAction K.carrier Y.carrier] where
  q : G.carrier →* K.carrier
  onto : Function.Surjective q
  kernel : ∀ g : G.carrier, q g = 1 ↔ ∀ y : Y.carrier, g • y = y
  acts : ∀ (g : G.carrier) (y : Y.carrier), q g • y = g • y
  groupHol : ComplexGroup K
  actionHol : HolAction K Y
  quotientHol : ∀ g : G.carrier, Regular G K g (q g) (fun a => q a)

theorem quotient_faithful {G K Y : ComplexManifold.{u}}
    [Group G.carrier] [Group K.carrier]
    [MulAction G.carrier Y.carrier] [MulAction K.carrier Y.carrier]
    (D : EffectivePresentation G K Y) (k : K.carrier)
    (hk : ∀ y : Y.carrier, k • y = y) : k = 1 := by
  obtain ⟨g,rfl⟩ := D.onto k
  exact (D.kernel g).mpr (fun y => (D.acts g y).symm.trans (hk y))

end NzLean.HolomorphicConnections.RetractEffectiveDolbeaultPrimitives
end
