import NonlinearBKNMorphism.Geometry.Subfibrations.AssociatedAtlas
import NonlinearBKNMorphism.Geometry.Subfibrations.ActionFlow
import NonlinearBKNMorphism.Geometry.ClassicalBundles.GeneralPrincipalFrame

/-!
# Associated quotient map of a principal reduction

An equivariant map over the base and a compatible fiber map descend to
the orbit quotients. From a local frame of the reduction we construct
an adapted frame of the larger principal bundle. Thus the induced map
of quotients has expression (s,y) ↦ (s,i y) in actual local products.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle

namespace NonlinearBKNMorphism.Subfibrations.Associated

universe u

variable {S G H : ComplexManifold.{u}} {P E Q F : Type u}
    [Group G.carrier] [Group H.carrier]
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [NormedSpace ℝ H.model] [IsScalarTower ℝ ℂ H.model]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Q] [ChartedSpace F Q]
    {A : Principal S H Q F} {D : Principal S G P E}

/-- The map of principal bundles underlying a reduction. No local
product formula or compatibility of chosen frames is assumed. -/
structure Reduction (A : Principal S H Q F) (D : Principal S G P E) where
  group : H.carrier →* G.carrier
  hol : MDifferentiable 𝓘(ℂ,H.model) 𝓘(ℂ,G.model) group
  map : Q → P
  smooth : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ map
  over : ∀ q, D.proj (map q) = A.proj q
  equivariant : ∀ q g, map (A.right q g) = D.right (map q) (group g)

namespace Reduction

variable (R : Reduction A D) {s : S.carrier} (c : Frame A s)


/-- Extend the section of the reduction to a principal frame of the
ambient bundle, shrinking only the base open set. -/
def extend (d : Frame D s) : Frame D s where
  dom := c.dom ∩ d.dom
  open_dom := c.open_dom.inter d.open_dom
  mem := ⟨c.mem,d.mem⟩
  sec := R.map ∘ c.sec
  coord p := (d.coord (R.map (c.sec (D.proj p))))⁻¹ * d.coord p
  smooth_sec := R.smooth.comp_contMDiffOn (c.smooth_sec.mono inter_subset_left)
  smooth_coord := by
    let _ := ClassicalBundles.Principal.principalLieGroup D
    let _ := ActionFlow.realLie (L := G.model) (G := G.carrier)
    have hm : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (c.sec ∘ D.proj) (D.proj ⁻¹' (c.dom ∩ d.dom)) :=
      c.smooth_sec.comp D.smoothProj.contMDiffOn (fun _ h => h.1)
    have h := d.smooth_coord.comp (R.smooth.comp_contMDiffOn hm) (by
      intro p hp
      change D.proj (R.map (c.sec (D.proj p))) ∈ d.dom
      rw [R.over,c.over _ hp.1]
      exact hp.2)
    exact h.inv.mul (d.smooth_coord.mono fun _ h => h.2)
  over t h := (R.over _).trans (c.over t h.1)
  coord_sec := by
    intro t ht g
    have hb : D.proj (R.map (c.sec t)) = t := (R.over _).trans (c.over _ ht.1)
    dsimp only [Function.comp_apply]
    rw [D.over,hb,coord_right D d _ (by rw [hb]; exact ht.2),inv_mul_cancel_left]
  recover := by
    intro p hp
    let x := R.map (c.sec (D.proj p))
    have hx : D.proj x = D.proj p := (R.over _).trans (c.over _ hp.1)
    have h := d.recover x (by rw [hx]; exact hp.2)
    rw [hx] at h
    change D.right x ((d.coord x)⁻¹ * d.coord p) = p
    have hh : D.right x (d.coord x)⁻¹ = d.sec (D.proj p) := by
      rw [← h,D.right_mul,congrArg d.coord h,mul_inv_cancel,D.right_one]
    rw [← D.right_mul,hh,d.recover _ hp.2]

def adapted : Frame D s := R.extend c (D.charts s).some

theorem adapted_sec (t : S.carrier) : (R.adapted c).sec t = R.map (c.sec t) := rfl

theorem adapted_coord (q : Q) (hq : A.proj q ∈ (R.adapted c).dom) :
    (R.adapted c).coord (R.map q) = R.group (c.coord q) := by
  have h₁ := (R.adapted c).coord_sec _ hq (R.group (c.coord q))
  rw [R.adapted_sec,← R.equivariant,c.recover _ hq.1] at h₁
  exact h₁


variable {Y Z : ComplexManifold.{u}}
    [MulAction G.carrier Y.carrier] [MulAction H.carrier Z.carrier]
    (C : Atlas A Z) (ha : HolomorphicAction G Y)

def ambient (R : Reduction A D) (C : Atlas A Z) (ha : HolomorphicAction G Y) :
    Atlas D Y := ⟨fun t => R.adapted (C.frame t),ha⟩

instance [C.Holomorphic] : (R.ambient C ha).Holomorphic where
  changeHol s t := by
    have hd := (Atlas.Holomorphic.changeHol (C := C) s t).mono
      (show (R.adapted (C.frame s)).dom ∩ (R.adapted (C.frame t)).dom ⊆
        (C.frame s).dom ∩ (C.frame t).dom from fun _ h => ⟨h.1.1,h.2.1⟩)
    apply (R.hol.comp_mdifferentiableOn hd).congr
    intro z hz
    have he : A.proj ((C.frame s).sec z) = z := (C.frame s).over _ hz.1.1
    exact R.adapted_coord (C.frame t) _ (by rw [he]; exact hz.2)


/-- Compatibility of the fiber map with the subgroup homomorphism. -/
structure FiberMap (R : Reduction A D) (Z Y : ComplexManifold.{u})
    [MulAction H.carrier Z.carrier] [MulAction G.carrier Y.carrier] where
  incl : Z.carrier → Y.carrier
  equivariant : ∀ h z, incl (h • z) = R.group h • incl z
  hol : MDifferentiable 𝓘(ℂ,Z.model) 𝓘(ℂ,Y.model) incl

variable {R} (i : R.FiberMap Z Y)

namespace FiberMap

def induced (i : R.FiberMap Z Y) (C : Atlas A Z) (ha : HolomorphicAction G Y) :
    C.Space → (R.ambient C ha).Space :=
  Quotient.lift (fun z : Q × Z.carrier => q D Y (R.map z.1) (i.incl z.2)) (by
    intro x y h
    change ∃ g : H.carrier, A.right x.1 g = y.1 ∧ g • y.2 = x.2 at h
    obtain ⟨g,hg,hy⟩ := h
    apply Quotient.sound
    exact ⟨R.group g,(R.equivariant x.1 g).symm.trans (congrArg R.map hg),
      (i.equivariant g y.2).symm.trans (congrArg i.incl hy)⟩)

theorem induced_mk (p : Q) (z : Z.carrier) :
    i.induced C ha (q A Z p z) = q D Y (R.map p) (i.incl z) := rfl

theorem over (x : C.Space) :
    (R.ambient C ha).proj (i.induced C ha x) = C.proj x := by
  obtain ⟨⟨p,z⟩,rfl⟩ := Quotient.exists_rep (show Total A Z from x)
  exact R.over p

theorem induced_inverse (s : S.carrier) (p : S.carrier × Z.carrier) :
    i.induced C ha ((C.product s).symm p) =
      ((R.ambient C ha).product s).symm (p.1,i.incl p.2) := rfl

theorem induced_product (s : S.carrier) {x : C.Space}
    (hx : C.proj x ∈ (R.adapted (C.frame s)).dom) :
    (R.ambient C ha).product s (i.induced C ha x) = (C.proj x,i.incl (C.product s x).2) := by
  have h := i.induced_inverse C ha s (C.product s x)
  rw [(C.product s).left_inv (show x ∈ (C.product s).source from hx.1)] at h
  rw [h,((R.ambient C ha).product s).right_inv (show
    ((C.product s x).1,i.incl (C.product s x).2) ∈ ((R.ambient C ha).product s).target
      from ⟨hx,mem_univ _⟩)]
  rfl

theorem injective (hi : Function.Injective i.incl) :
    Function.Injective (i.induced C ha) := by
  intro x y h
  let s := C.proj x
  have he : C.proj x = C.proj y :=
    (i.over C ha x).symm.trans ((congrArg (R.ambient C ha).proj h).trans (i.over C ha y))
  have hx : C.proj x ∈ (R.adapted (C.frame s)).dom := (R.adapted (C.frame s)).mem
  have hy : C.proj y ∈ (R.adapted (C.frame s)).dom := he ▸ hx
  have hh := congrArg ((R.ambient C ha).product s) h
  rw [i.induced_product C ha s hx,i.induced_product C ha s hy] at hh
  exact (C.product s).injOn hx.1 hy.1 (Prod.ext he (hi (congrArg Prod.snd hh)))


theorem induced_germ (s : S.carrier) {x : C.Space}
    (hx : x ∈ (C.product s).source) :
    i.induced C ha =ᶠ[𝓝 x]
      ((R.ambient C ha).product s).symm ∘ Prod.map id i.incl ∘ C.product s := by
  filter_upwards [(C.product s).open_source.eventually_mem hx] with y hy
  have h := i.induced_inverse C ha s (C.product s y)
  rwa [(C.product s).left_inv hy] at h

end FiberMap
end Reduction
end NonlinearBKNMorphism.Subfibrations.Associated
