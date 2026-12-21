import NonlinearBKNMorphism.Geometry.FlatBundles.ClosedFiberEquivarianceLocus
import NonlinearBKNMorphism.Geometry.FlatBundles.HomogeneousTaylorIntertwiners
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import NonlinearBKNMorphism.Geometry.FlatBundles.JointMonodromyRadical

noncomputable section
namespace ComplexFiberBundle.Geometry.FlatBundles.JointAuxiliary
open NzLean.NonlinearHarmonicMetrics.Definition520
open AffineCoordinates Set
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n m : ℕ}
abbrev Space (n : ℕ) := Fin n → ℂ
abbrev Mat (n : ℕ) := Module.End ℂ (Space n)

/-- In matrix coordinates, projection of the subgroup graph gives
closedness of the image of a regular homomorphism. This includes
homomorphisms defined only on a closed subgroup of the ambient GL. -/
theorem image_closed {G H I K : Type} [Group G] [Group H] [Finite I] [Finite K]
    {a : G → I → ℂ} {b : H → K → ℂ} (ha : GroupCoordinates a)
    (hb : GroupCoordinates b) (D : Subgroup G) (hD : zar a (D : Set G) = D)
    (f : D →* H) (hf : PolyMap (a ∘ Subtype.val) b f) :
    zar b (Set.range f) = Set.range f := by
  let L := (D.subtype.prod f).range
  have he : Prod.snd '' (L : Set (G × H)) = Set.range f := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x,rfl⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨(x.val,f x),⟨x,rfl⟩,rfl⟩
  refine Set.Subset.antisymm ?_ (subset_zar _ _)
  intro y hy
  rw [← he,← project_snd ha hb L] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  have fst : PolyMap (pairCoords a b) a Prod.fst :=
    fun i => poly_var (pairCoords a b) (Sum.inl i)
  have hz₁ : z.1 ∈ D := by
    change z.1 ∈ (D : Set G)
    rw [← hD]
    apply fst.maps_zar _ hz
    rintro _ ⟨x,rfl⟩
    exact subset_zar a _ x.property
  let x : D := ⟨z.1,hz₁⟩
  refine ⟨x,hb.injective ?_⟩
  funext j
  obtain ⟨p,hp⟩ := hf j
  refine (hp x).symm.trans ?_
  apply sub_eq_zero.mp
  apply ((poly_eval fst p).sub (poly_var (pairCoords a b) (Sum.inr j))).zero_on
    (D := (L : Set (G × H))) _ hz
  rintro _ ⟨w,rfl⟩
  exact sub_eq_zero.mpr (hp w)

def L (m : ℕ) (i : Fin n) : Fin (n+m) := finSumFinEquiv (Sum.inl i)
def R (n : ℕ) (j : Fin m) : Fin (n+m) := finSumFinEquiv (Sum.inr j)

def split (n m : ℕ) : Space (n+m) ≃ₗ[ℂ] Space n × Space m :=
  (LinearEquiv.piCongrLeft' ℂ (fun _ => ℂ) finSumFinEquiv.symm).trans
    (LinearEquiv.sumArrowLequivProdArrow _ _ _ _)

def diagonalRing (n m : ℕ) : Mat n × Mat m →+* Mat (n+m) :=
  ((split n m).symm.conjRingEquiv).toRingHom.comp
    { toFun := fun p => p.1.prodMap p.2
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }

def block : LinearUnits n × LinearUnits m →* LinearUnits (n+m) where
  toFun p :=
    { val := diagonalRing n m (p.1.val,p.2.val)
      inv := diagonalRing n m ((p.1⁻¹).val,(p.2⁻¹).val)
      val_inv := by
        rw [← map_mul]
        exact (congrArg (diagonalRing n m)
          (Prod.ext p.1.val_inv p.2.val_inv)).trans (map_one _)
      inv_val := by
        rw [← map_mul]
        exact (congrArg (diagonalRing n m)
          (Prod.ext p.1.inv_val p.2.inv_val)).trans (map_one _) }
  map_one' := Units.ext (map_one (diagonalRing n m))
  map_mul' p q := Units.ext (map_mul (diagonalRing n m)
    (p.1.val,p.2.val) (q.1.val,q.2.val))

lemma diagonal_apply (p : Mat n × Mat m) (x : Space (n+m)) :
    split n m (diagonalRing n m p x) =
      (p.1 (fun i => x (L m i)),p.2 (fun j => x (R n j))) := by
  exact (split n m).apply_symm_apply _

lemma diagonal_injective : Function.Injective (diagonalRing n m) := by
  intro a b h
  have e : a.1.prodMap a.2 = b.1.prodMap b.2 :=
    (split n m).symm.conjRingEquiv.injective h
  exact Prod.ext
    (LinearMap.ext fun x => congrArg Prod.fst (LinearMap.congr_fun e (x,0)))
    (LinearMap.ext fun y => congrArg Prod.snd (LinearMap.congr_fun e (0,y)))

lemma block_injective : Function.Injective (block (n:=n) (m:=m)) := by
  intro a b h
  have e : (a.1.val,a.2.val) = (b.1.val,b.2.val) :=
    diagonal_injective (congrArg Units.val h)
  exact Prod.ext (Units.ext (congrArg Prod.fst e)) (Units.ext (congrArg Prod.snd e))

private def part (b : Bool) (g : LinearUnits n) : Mat n :=
  if b then g.val else (g⁻¹).val

private lemma diag_part (p : LinearUnits n × LinearUnits m) (b : Bool) :
    part b (block p) = diagonalRing n m (part b p.1,part b p.2) := by
  cases b <;> rfl

private lemma part_L (p : LinearUnits n × LinearUnits m) (b : Bool)
    (x : Space (n+m)) (i : Fin n) :
    part b (block p) x (L m i) = part b p.1 (fun k => x (L m k)) i := by
  rw [diag_part]
  exact congrFun (congrArg Prod.fst (diagonal_apply _ x)) i

private lemma part_R (p : LinearUnits n × LinearUnits m) (b : Bool)
    (x : Space (n+m)) (j : Fin m) :
    part b (block p) x (R n j) = part b p.2 (fun k => x (R n k)) j := by
  rw [diag_part]
  exact congrFun (congrArg Prod.snd (diagonal_apply _ x)) j

private lemma LL (p : LinearUnits n × LinearUnits m) (b : Bool) (i j : Fin n) :
    entries (block p) (b,L m i,L m j) = entries p.1 (b,i,j) := by
  change part b (block p) (fun k => if k = L m j then 1 else 0) (L m i) = _
  rw [part_L]
  simp only [L,Equiv.apply_eq_iff_eq,Sum.inl.injEq]
  rfl

private lemma RR (p : LinearUnits n × LinearUnits m) (b : Bool) (i j : Fin m) :
    entries (block p) (b,R n i,R n j) = entries p.2 (b,i,j) := by
  change part b (block p) (fun k => if k = R n j then 1 else 0) (R n i) = _
  rw [part_R]
  simp only [R,Equiv.apply_eq_iff_eq,Sum.inr.injEq]
  rfl

private lemma LR (p : LinearUnits n × LinearUnits m) (b : Bool) (i : Fin n) (j : Fin m) :
    entries (block p) (b,L m i,R n j) = 0 := by
  change part b (block p) (fun k => if k = R n j then 1 else 0) (L m i) = _
  rw [part_L]
  simp only [L,R,Equiv.apply_eq_iff_eq,reduceCtorEq,ite_false]
  exact congrFun (map_zero (part b p.1)) i

private lemma RL (p : LinearUnits n × LinearUnits m) (b : Bool) (i : Fin m) (j : Fin n) :
    entries (block p) (b,R n i,L m j) = 0 := by
  change part b (block p) (fun k => if k = L m j then 1 else 0) (R n i) = _
  rw [part_R]
  simp only [L,R,Equiv.apply_eq_iff_eq,reduceCtorEq,ite_false]
  exact congrFun (map_zero (part b p.2)) i

theorem block_poly :
    PolyMap productEntries entries (block (n:=n) (m:=m)) := by
  rintro ⟨b,i,j⟩
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m:=n) (n:=m)).surjective i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=n) (n:=m)).surjective j
  rcases i with i|i <;> rcases j with j|j
  · refine ⟨MvPolynomial.X (Sum.inl (b,i,j)),?_⟩
    intro p
    rw [MvPolynomial.eval_X]
    exact (LL p b i j).symm
  · refine ⟨0,?_⟩
    intro p
    rw [map_zero]
    exact (LR p b i j).symm
  · refine ⟨0,?_⟩
    intro p
    rw [map_zero]
    exact (RL p b i j).symm
  · refine ⟨MvPolynomial.X (Sum.inr (b,i,j)),?_⟩
    intro p
    rw [MvPolynomial.eval_X]
    exact (RR p b i j).symm

def readSlot : Slot n ⊕ Slot m → Slot (n+m)
  | .inl (b,i,j) => (b,L m i,L m j)
  | .inr (b,i,j) => (b,R n i,R n j)

theorem read (p : LinearUnits n × LinearUnits m) (i : Slot n ⊕ Slot m) :
    entries (block p) (readSlot i) = productEntries p i := by
  rcases i with ⟨b,i,j⟩|⟨b,i,j⟩
  · exact LL p b i j
  · exact RR p b i j

lemma image_closed_block (D : Subgroup (LinearUnits n × LinearUnits m))
    (hc : productZarClosure (D : Set (LinearUnits n × LinearUnits m)) = D) :
    zarClosure (D.map block : Set (LinearUnits (n+m))) = (D.map block : Set (LinearUnits (n+m))) := by
  let f := block.comp D.subtype
  have hf : PolyMap (productEntries ∘ Subtype.val) entries f := by
    intro k
    obtain ⟨p,hp⟩ := block_poly (n:=n) (m:=m) k
    exact ⟨p,fun g => hp g.val⟩
  have he : (D.map block : Set (LinearUnits (n+m))) = Set.range f := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
  change zarClosure (D.map block : Set (LinearUnits (n+m))) =
    (D.map block : Set (LinearUnits (n+m)))
  rw [he]
  exact image_closed ((linearUnitCoordinates n).prod (linearUnitCoordinates m))
    (linearUnitCoordinates _) D hc f hf

theorem radical_block (D : Subgroup (LinearUnits n × LinearUnits m))
    (hD : TrivialProductUnipotentRadical (D : Set (LinearUnits n × LinearUnits m))) :
    TrivialUnipotentRadical (D.map block : Set (LinearUnits (n+m))) := by
  intro U hU hc hco hn hu g hg
  let W := U.comap (block (n:=n) (m:=m))
  have hsub : (W : Set (LinearUnits n × LinearUnits m)) ⊆ D := by
    intro x hx
    obtain ⟨y,hy,h⟩ := hU hx
    exact block_injective h ▸ hy
  have hw : productZarClosure (W : Set (LinearUnits n × LinearUnits m)) = W := by
    refine Set.Subset.antisymm ?_ (subset_zar _ _)
    intro x hx
    change block x ∈ (U : Set (LinearUnits (n+m)))
    rw [← hc]
    exact block_poly.maps_zar (D := (W : Set (LinearUnits n × LinearUnits m)))
      (E := (U : Set (LinearUnits (n+m))))
      (fun y hy => subset_zar _ _ hy) hx
  have hconnected : IsConnected (productEntries '' (W : Set (LinearUnits n × LinearUnits m))) := by
    let r : (Slot (n+m) → ℂ) → (Slot n ⊕ Slot m → ℂ) := fun a i => a (readSlot i)
    have hr : Continuous r := continuous_pi (fun i => continuous_apply (readSlot i))
    have he : productEntries '' (W : Set (LinearUnits n × LinearUnits m)) =
        r '' (entries '' (U : Set (LinearUnits (n+m)))) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨x,hx,rfl⟩
        exact ⟨_,⟨block x,hx,rfl⟩,funext (read x)⟩
      · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
        obtain ⟨y,hy,rfl⟩ := hU hx
        exact ⟨y,hx,(funext (read y)).symm⟩
    rw [he]
    exact hco.image r hr.continuousOn
  have hnormal (x) (hx : x ∈ D) (y) (hy : y ∈ W) : x*y*x⁻¹ ∈ W := by
    change block (x*y*x⁻¹) ∈ U
    rw [map_mul,map_mul,map_inv]
    exact hn (block x) ⟨x,hx,rfl⟩ (block y) hy
  have hunip (x) (hx : x ∈ W) : IsProductUnipotent x := by
    obtain ⟨k,hk⟩ := hu (block x) hx
    refine ⟨k,diagonal_injective ?_⟩
    rw [map_pow,map_sub,map_one,map_zero]
    exact hk
  obtain ⟨x,hx,rfl⟩ := hU hg
  rw [hD W hsub hw hconnected hnormal hunip x hg,map_one]

universe w
variable {S : KahlerBase.{w}} (X Y : ReductiveOfKahlerType S)

abbrev Ambient := LinearUnits X.G.n × LinearUnits Y.G.n

lemma closed_joint :
    productZarClosure (jointMonodromyClosure X Y : Set (Ambient X Y)) =
      (jointMonodromyClosure X Y : Set (Ambient X Y)) := by
  refine Set.Subset.antisymm ?_ (subset_zar _ _)
  intro g hg p hp
  exact hg p (fun z hz => hz p hp)

/-- The joint algebraic group, in the single faithful GL presentation
required by Definition 5.20. Its ordinary and inverse matrix slots are
the corresponding blocks of the two endpoints. -/
abbrev auxiliary : ReductiveGroup where
  n := X.G.n + Y.G.n
  subgroup := (jointMonodromyClosure X Y).map block
  closed := image_closed_block _ (closed_joint X Y)
  reductive := radical_block _ (joint_monodromy_projections_and_radical X Y).2.2

def pairRep : S.PiOne →* jointMonodromyClosure X Y :=
  (pairedMonodromy X Y).codRestrict (jointMonodromyClosure X Y)
    (fun γ => subset_zar productEntries
      ((pairedMonodromy X Y).range : Set (Ambient X Y)) ⟨γ,rfl⟩)

def encode : jointMonodromyClosure X Y →* (auxiliary X Y).Points :=
  (block.comp (jointMonodromyClosure X Y).subtype).codRestrict
    (auxiliary X Y).subgroup (fun p => ⟨p.val,p.property,rfl⟩)

theorem bijective : Function.Bijective (encode X Y) := by
  constructor
  · intro x y h
    exact Subtype.ext (block_injective (congrArg Subtype.val h))
  · intro u
    obtain ⟨x,hx,h⟩ := u.property
    exact ⟨⟨x,hx⟩,Subtype.ext h⟩

def identify : jointMonodromyClosure X Y ≃* (auxiliary X Y).Points :=
  MulEquiv.ofBijective (encode X Y) (bijective X Y)

def sigma : S.PiOne →* (auxiliary X Y).Points :=
  (identify X Y).toMonoidHom.comp (pairRep X Y)

theorem dense_sigma :
    zarClosure (n := X.G.n + Y.G.n)
      (Set.range (fun γ : S.PiOne => (sigma X Y γ).val)) =
      ((auxiliary X Y).subgroup : Set (LinearUnits (X.G.n+Y.G.n))) := by
  let E := Set.range (fun γ : S.PiOne => (sigma X Y γ).val)
  apply Set.Subset.antisymm
  · intro g hg
    have hc : g ∈ zarClosure ((auxiliary X Y).subgroup : Set (LinearUnits (X.G.n+Y.G.n))) := by
      intro p hp
      apply hg p
      rintro _ ⟨γ,rfl⟩
      exact hp _ (sigma X Y γ).property
    rw [(auxiliary X Y).closed] at hc
    exact hc
  rintro _ ⟨x,hx,rfl⟩
  exact block_poly.maps_zar
    (D := ((pairedMonodromy X Y).range : Set (Ambient X Y))) (E := E)
    (by rintro _ ⟨γ,rfl⟩; exact subset_zar entries E ⟨γ,rfl⟩) hx

lemma sigma_reductive : (auxiliary X Y).ReductiveRep (sigma X Y) := by
  unfold ReductiveGroup.ReductiveRep
  rw [dense_sigma]
  exact (auxiliary X Y).reductive

def proj₁ : jointMonodromyClosure X Y →* X.G.Points :=
  ((MonoidHom.fst (LinearUnits X.G.n) (LinearUnits Y.G.n)).comp
    (jointMonodromyClosure X Y).subtype).codRestrict X.G.subgroup
    (fun p => (joint_monodromy_in_product X Y p.val p.property).1)

def proj₂ : jointMonodromyClosure X Y →* Y.G.Points :=
  ((MonoidHom.snd (LinearUnits X.G.n) (LinearUnits Y.G.n)).comp
    (jointMonodromyClosure X Y).subtype).codRestrict Y.G.subgroup
    (fun p => (joint_monodromy_in_product X Y p.val p.property).2)

def p₁ : (auxiliary X Y).Points →* X.G.Points :=
  (proj₁ X Y).comp (identify X Y).symm.toMonoidHom

def p₂ : (auxiliary X Y).Points →* Y.G.Points :=
  (proj₂ X Y).comp (identify X Y).symm.toMonoidHom

lemma p₁_algebraic : (auxiliary X Y).Algebraic X.G (p₁ X Y) := by
  intro i
  refine ⟨MvPolynomial.X (readSlot (m:=Y.G.n) (Sum.inl i)),?_⟩
  intro g
  obtain ⟨z,rfl⟩ := (identify X Y).surjective g
  rw [MvPolynomial.eval_X]
  change X.G.coord (proj₁ X Y ((identify X Y).symm (identify X Y z))) i = _
  rw [MulEquiv.symm_apply_apply]
  exact (read z.val (.inl i)).symm

lemma p₂_algebraic : (auxiliary X Y).Algebraic Y.G (p₂ X Y) := by
  intro i
  refine ⟨MvPolynomial.X (readSlot (n:=X.G.n) (Sum.inr i)),?_⟩
  intro g
  obtain ⟨z,rfl⟩ := (identify X Y).surjective g
  rw [MvPolynomial.eval_X]
  change Y.G.coord (proj₂ X Y ((identify X Y).symm (identify X Y z))) i = _
  rw [MulEquiv.symm_apply_apply]
  exact (read z.val (.inr i)).symm

lemma p₁_sigma : (p₁ X Y).comp (sigma X Y) = X.ρ := by
  apply MonoidHom.ext
  intro γ
  change proj₁ X Y ((identify X Y).symm (identify X Y (pairRep X Y γ))) = X.ρ γ
  rw [MulEquiv.symm_apply_apply]
  rfl

lemma p₂_sigma : (p₂ X Y).comp (sigma X Y) = Y.ρ := by
  apply MonoidHom.ext
  intro γ
  change proj₂ X Y ((identify X Y).symm (identify X Y (pairRep X Y γ))) = Y.ρ γ
  rw [MulEquiv.symm_apply_apply]
  rfl

variable {X Y}

def JointEquivariant (F : FlatMorphism X Y) : Prop :=
  ∀ (g : jointMonodromyClosure X Y) (y : X.Y.carrier),
    F.ψ (X.act (proj₁ X Y g) y) = Y.act (proj₂ X Y g) (F.ψ y)

/-- The precise canonical choices of auxiliary data in Definition 5.20. -/
def CanonicalData (F : FlatMorphism X Y) : Prop :=
  (auxiliary X Y).ReductiveRep (sigma X Y) ∧
  (auxiliary X Y).Algebraic X.G (p₁ X Y) ∧
  (auxiliary X Y).Algebraic Y.G (p₂ X Y) ∧
  (p₁ X Y).comp (sigma X Y) = X.ρ ∧ (p₂ X Y).comp (sigma X Y) = Y.ρ ∧
  ∀ (g : (auxiliary X Y).Points) (y : X.Y.carrier),
    F.ψ (X.act (p₁ X Y g) y) = Y.act (p₂ X Y g) (F.ψ y)

theorem canonical {F : FlatMorphism X Y} (hF : JointEquivariant F) : CanonicalData F :=
  ⟨sigma_reductive X Y,p₁_algebraic X Y,p₂_algebraic X Y,p₁_sigma X Y,p₂_sigma X Y,
    fun g => hF ((identify X Y).symm g)⟩

theorem admissible {F : FlatMorphism X Y} (hF : JointEquivariant F) : IsAdmissible F :=
  ⟨auxiliary X Y,sigma X Y,p₁ X Y,p₂ X Y,canonical hF⟩

theorem joint_equivariant {F : FlatMorphism X Y} (hF : IsAdmissible F) :
    JointEquivariant F := by
  obtain ⟨H,σ,a,b,_,ha,hb,h₁,h₂,he⟩ := hF
  let f := (X.G.subgroup.subtype.comp a).prod (Y.G.subgroup.subtype.comp b)
  have hp : PolyMap H.coord
      productEntries f := by
    rintro (i|j)
    · obtain ⟨p,h⟩ := ha i
      exact ⟨p,fun x => (h x).symm⟩
    · obtain ⟨p,h⟩ := hb j
      exact ⟨p,fun x => (h x).symm⟩
  have hcl : productZarClosure (Set.range f) = Set.range f :=
    image_closed (linearUnitCoordinates H.n)
      ((linearUnitCoordinates X.G.n).prod (linearUnitCoordinates Y.G.n))
      H.subgroup H.closed f hp
  intro g y
  have hg : g.val ∈ Set.range f := by
    rw [← hcl]
    intro p h
    apply g.property p
    rintro _ ⟨γ,rfl⟩
    apply h
    refine ⟨σ γ,?_⟩
    change ((a (σ γ)).val,(b (σ γ)).val) = ((X.ρ γ).val,(Y.ρ γ).val)
    rw [show a (σ γ) = X.ρ γ from DFunLike.congr_fun h₁ γ,
        show b (σ γ) = Y.ρ γ from DFunLike.congr_fun h₂ γ]
  obtain ⟨z,hz⟩ := hg
  have eq₁ : proj₁ X Y g = a z := Subtype.ext (congrArg Prod.fst hz.symm)
  have eq₂ : proj₂ X Y g = b z := Subtype.ext (congrArg Prod.snd hz.symm)
  rw [eq₁,eq₂]
  exact he z y

end ComplexFiberBundle.Geometry.FlatBundles.JointAuxiliary
end

noncomputable section
namespace ComplexFiberBundle.Geometry.FlatBundles.JointAuxiliary
open NzLean.NonlinearHarmonicMetrics.Definition520
open AffineCoordinates Set OrbitIncidence Equivariance
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- A pushout of commutative rings is generated by the two factors.
Factoring through the subring avoids any presentation of the tensor
product and does not assume that products of spaces are affine charts. -/
lemma pushout_generated {A B C D : CommRingCat.{0}}
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (h : IsPushout f g i j) (R : Subring D)
    (hi : ∀ b, i b ∈ R) (hj : ∀ c, j c ∈ R) (r : D) : r ∈ R := by
  let u : B ⟶ CommRingCat.of R := CommRingCat.ofHom (i.hom.codRestrict R hi)
  let v : C ⟶ CommRingCat.of R := CommRingCat.ofHom (j.hom.codRestrict R hj)
  let m : CommRingCat.of R ⟶ D := CommRingCat.ofHom R.subtype
  have e : f ≫ u = g ≫ v := by
    apply CommRingCat.hom_ext
    apply DFunLike.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun t : A ⟶ D => t x) h.w
  have ee : h.desc u v e ≫ m = 𝟙 D := by
    apply h.hom_ext
    · rw [← Category.assoc,h.inl_desc,Category.comp_id]
      rfl
    · rw [← Category.assoc,h.inr_desc,Category.comp_id]
      rfl
  have hmem : (h.desc u v e ≫ m) r ∈ R := (h.desc u v e r).property
  rw [ee] at hmem
  exact hmem

lemma product_pullback (G H : ComplexScheme) :
    IsPullback (prod.fst : G ⨯ H ⟶ G).left (prod.snd : G ⨯ H ⟶ H).left G.hom H.hom :=
  IsPullback.of_iso_pullback ⟨(Over.w _).trans (Over.w _).symm⟩
    (Over.prodLeftIsoPullback G H)
    (Over.prodLeftIsoPullback_hom_fst G H) (Over.prodLeftIsoPullback_hom_snd G H)

variable {G H : ComplexScheme} {A B I J : Type}
    {a : A → I → ℂ} {b : B → J → ℂ}
    {p : A ≃ ComplexPoint G} {q : B ≃ ComplexPoint H}

/-- The given matrix presentation on complex points is a closed affine
embedding of the algebraic group. Its coordinate ring is generated
by the ordinary and inverse matrix entries. -/
structure AffinePresentation (a : A → I → ℂ) (G : ComplexScheme)
    (p : A ≃ ComplexPoint G) where
  affine : IsAffine G.left
  coord : I → Γ(G.left,⊤)
  gen : Function.Surjective (MvPolynomial.eval₂Hom (scalarSections G ⊤) coord)
  entries : ∀ x i, valueAt (p x) (U := ⊤) (TopologicalSpace.Opens.mem_top _) (coord i) = a x i

def ev (x : ComplexPoint G) : Γ(G.left,⊤) →+* ℂ :=
  (x.left.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom

lemma ev_eq (x : ComplexPoint G) : ev x = valueAt x (U := ⊤) (TopologicalSpace.Opens.mem_top _) := by
  have he : x.left.appLE ⊤ ⊤ (point_le x (U := ⊤) (TopologicalSpace.Opens.mem_top _)) = x.left.appTop := by
    unfold Scheme.Hom.appLE
    exact Category.comp_id _
  unfold ev valueAt
  rw [he]

lemma ev_pull (f : G ⟶ H) (x : ComplexPoint G) (s : Γ(H.left,⊤)) :
    ev x (f.left.appTop s) = ev (x ≫ f) s := by
  unfold ev
  rw [Over.comp_left,Scheme.Hom.comp_appTop]
  rfl

lemma AffinePresentation.eval_poly (h : AffinePresentation a G p)
    (s : Γ(G.left,⊤)) : IsPoly a (fun x => ev (p x) s) := by
  obtain ⟨f,rfl⟩ := h.gen s
  refine ⟨f,fun x => ?_⟩
  dsimp only
  rw [ev_eq,valueAt_poly]
  simp only [h.entries]

def together (p : A ≃ ComplexPoint G) (q : B ≃ ComplexPoint H)
    (x : A × B) : ComplexPoint (G ⨯ H) := prod.lift (p x.1) (q x.2)

def polynomialSections (a : A → I → ℂ) (b : B → J → ℂ)
    (p : A ≃ ComplexPoint G) (q : B ≃ ComplexPoint H) : Subring Γ((G ⨯ H).left,⊤) where
  carrier := {s | IsPoly (pairCoords a b) (fun x => ev (together p q x) s)}
  zero_mem' := by
    change IsPoly (pairCoords a b) (fun x => ev (together p q x) 0)
    simp only [map_zero]
    exact poly_const _ _
  one_mem' := by
    change IsPoly (pairCoords a b) (fun x => ev (together p q x) 1)
    simp only [map_one]
    exact poly_const _ _
  add_mem' := by
    intro s t hs ht
    change IsPoly (pairCoords a b) (fun x => ev (together p q x) (s+t))
    simp only [map_add]
    exact IsPoly.add hs ht
  mul_mem' := by
    intro s t hs ht
    change IsPoly (pairCoords a b) (fun x => ev (together p q x) (s*t))
    simp only [map_mul]
    exact IsPoly.mul hs ht
  neg_mem' := by
    intro s hs
    change IsPoly (pairCoords a b) (fun x => ev (together p q x) (-s))
    simp only [map_neg]
    simpa only [zero_sub] using (poly_const (pairCoords a b) 0).sub
      (show IsPoly (pairCoords a b) (fun x => ev (together p q x) s) from hs)

lemma product_poly (hp : AffinePresentation a G p) (hq : AffinePresentation b H q)
    (s : Γ((G ⨯ H).left,⊤)) :
    IsPoly (pairCoords a b) (fun x => ev (together p q x) s) := by
  have := hp.affine
  have := hq.affine
  apply pushout_generated (isPushout_appTop_of_isPullback (product_pullback G H))
    (polynomialSections a b p q) _ _ s
  · intro t
    change IsPoly (pairCoords a b) (fun x => ev (together p q x) ((prod.fst : G ⨯ H ⟶ G).left.appTop t))
    simp only [ev_pull,together,prod.lift_fst]
    exact (hp.eval_poly t).comp
      (show PolyMap (pairCoords a b) a Prod.fst from fun i => poly_var _ (Sum.inl i))
  · intro t
    change IsPoly (pairCoords a b) (fun x => ev (together p q x) ((prod.snd : G ⨯ H ⟶ H).left.appTop t))
    simp only [ev_pull,together,prod.lift_snd]
    exact (hq.eval_poly t).comp
      (show PolyMap (pairCoords a b) b Prod.snd from fun i => poly_var _ (Sum.inr i))

/-- Closedness in the actual product scheme implies closedness in the
paired matrix coordinates. The proof uses the coordinate ring of the
fiber product, not the product of two Zariski topologies. -/
theorem product_closed (hp : AffinePresentation a G p) (hq : AffinePresentation b H q)
    {C : Set (ComplexPoint G × ComplexPoint H)} (hC : ZariskiClosedPairs C) :
    let D := {x : A × B | (p x.1,q x.2) ∈ C}
    zar (pairCoords a b) D = D := by
  intro D
  apply Set.Subset.antisymm _ (subset_zar _ _)
  intro x hx
  obtain ⟨Z,hZ,he⟩ := hC
  have hd (y : A × B) : y ∈ D ↔ underlying (together p q y) ∈ Z := by
    unfold D
    rw [he]
    rfl
  rw [hd]
  by_contra h
  have := hp.affine
  have := hq.affine
  have : IsAffine (G ⨯ H).left := IsAffine.of_isPullback (product_pullback G H)
  let W : (G ⨯ H).left.Opens := ⟨Zᶜ,hZ.isOpen_compl⟩
  obtain ⟨s,hs,hx'⟩ := (isAffineOpen_top (G ⨯ H).left).exists_basicOpen_le
    (V := W) ⟨underlying (together p q x),h⟩ trivial
  have hz : ev (together p q x) s = 0 := by
    apply (product_poly hp hq s).zero_on _ hx
    intro y hy
    rw [ev_eq]
    by_contra hn
    exact hs ((valueAt_nonzero _ (TopologicalSpace.Opens.mem_top _) s).mpr hn) ((hd y).mp hy)
  rw [ev_eq] at hz
  exact (valueAt_nonzero _ (TopologicalSpace.Opens.mem_top _) s).mp hx' hz

end ComplexFiberBundle.Geometry.FlatBundles.JointAuxiliary
end

noncomputable section
namespace ComplexFiberBundle.Geometry.FlatBundles.JointAuxiliary
open NzLean.NonlinearHarmonicMetrics.Definition520
open AffineCoordinates Set OrbitIncidence Equivariance
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open LinearSlice.Chow LinearTaylor NonlinearHodge.PaperGeometry
open scoped Manifold Topology Classical
open Filter
universe w
variable {S : KahlerBase.{w}} {X Y : ReductiveOfKahlerType S}

/-- An algebraic presentation of the group, the fiber and the action.
The scheme action is identified pointwise with the action of the
original object in Definition 5.20. -/
structure AlgebraicFiber (X : ReductiveOfKahlerType S) where
  G : ComplexScheme
  [group : GrpObj G]
  reduced : ReducedFiniteType G
  points : X.G.Points ≃ ComplexPoint G
  affine : AffinePresentation X.G.coord G points
  multiplication : ∀ g h, points (g*h) =
    CartesianMonoidalCategory.lift (points g) (points h) ≫ MonObj.mul (X := G)
  P : ComplexScheme
  smooth : SmoothQuasiProjective P
  separated : AlgebraicGeometry.IsSeparated P.hom
  fiber : X.Y.carrier ≃ ComplexPoint P
  action : AlgebraicAction G P
  act : ∀ g y, fiber (X.act g y) = action.onPoints (points g) (fiber y)



/-- An identification with the analytification of a smooth variety.
Near every point use an algebraic affine chart and a closed embedding
of that chart. The chart coordinates induce the given topology,
are holomorphic and have locally holomorphic inverse in the sense of
embedded complex submanifolds. -/
def CompatibleFiber (M : AlgebraicFiber X) : Prop :=
  ∀ x : X.Y.carrier, ∃ (U : M.P.left.Opens) (n : ℕ) (s : Fin n → Γ(M.P.left,U)),
    let D := {y | underlying (M.fiber y) ∈ U}
    let v := fun y : X.Y.carrier => fun i : Fin n =>
      if h : underlying (M.fiber y) ∈ U then valueAt (M.fiber y) h (s i) else (0 : ℂ)
    IsAffineOpen U ∧ Function.Surjective (MvPolynomial.eval₂Hom (scalarSections M.P U) s) ∧
    x ∈ D ∧ IsOpen D ∧ Topology.IsEmbedding (fun y : D => v y.val) ∧
    MDifferentiableOn 𝓘(ℂ,X.Y.model) 𝓘(ℂ,Fin n → ℂ) v D ∧
    ∃ L : (Fin n → ℂ) → X.Y.model, AnalyticAt ℂ L (v x) ∧
      ∀ᶠ y in 𝓝 x, chartAt X.Y.model x y = L (v y)

/-- A projective presentation fixes the analytification of the given
projective variety, with an explicit biholomorphism from the original
fiber. In particular the presentation does not depend on F. -/
structure ProjectiveFiber (M : AlgebraicFiber X) where
  I : Type
  [finite : Fintype I]
  d : ℕ
  u : ComplexPoint M.P → V I
  [topology : TopologicalSpace (ComplexPoint M.P)]
  [charts : ChartedSpace (Domain d) (ComplexPoint M.P)]
  variety : Analytification M.P u d
  hol : MDifferentiable 𝓘(ℂ,X.Y.model) 𝓘(ℂ,Domain d) M.fiber
  inv : MDifferentiable 𝓘(ℂ,Domain d) 𝓘(ℂ,X.Y.model) M.fiber.symm

def onVarieties (M : AlgebraicFiber X) (N : AlgebraicFiber Y)
    (F : FlatMorphism X Y) : ComplexPoint M.P → ComplexPoint N.P :=
  N.fiber ∘ F.ψ.toFun ∘ M.fiber.symm

theorem holomorphic_of_differentiable {P Q : ComplexScheme}
    {d m : ℕ} [TopologicalSpace (ComplexPoint P)] [TopologicalSpace (ComplexPoint Q)]
    [ChartedSpace (Domain d) (ComplexPoint P)]
    [ChartedSpace (Domain m) (ComplexPoint Q)]
    [IsManifold 𝓘(ℂ,Domain d) 1 (ComplexPoint P)]
    [IsManifold 𝓘(ℂ,Domain m) 1 (ComplexPoint Q)]
    (f : ComplexPoint P → ComplexPoint Q)
    (hf : MDifferentiable 𝓘(ℂ,Domain d) 𝓘(ℂ,Domain m) f) : Holomorphic d m f := by
  refine ⟨hf.continuous,?_⟩
  intro x
  let u := chartAt (Domain d) x
  let b := chartAt (Domain m) (f x)
  let g : Domain d → Domain m := b ∘ f ∘ u.symm
  let W := u.target ∩ u.symm ⁻¹' (f ⁻¹' b.source)
  have ow : IsOpen W := u.isOpen_inter_preimage_symm (b.open_source.preimage hf.continuous)
  have hx : u x ∈ W := by
    refine ⟨u.map_source (mem_chart_source _ x), ?_⟩
    change f (u.symm (u x)) ∈ b.source
    rw [u.left_inv (mem_chart_source _ x)]
    exact mem_chart_source _ (f x)
  have hg : DifferentiableOn ℂ g W := by
    intro y hy
    have du := (mdifferentiable_chart (I := 𝓘(ℂ,Domain d)) x).mdifferentiableAt_symm hy.1
    have db := (mdifferentiable_chart (I := 𝓘(ℂ,Domain m)) (f x)).mdifferentiableAt hy.2
    exact (mdifferentiableAt_iff_differentiableAt.mp
      ((db.comp _ (hf (u.symm y))).comp y du)).differentiableWithinAt
  exact MultiComplexRegularity.differentiableOn_analyticOnNhd ow hg _ hx

theorem projective_map (M : AlgebraicFiber X) (N : AlgebraicFiber Y)
    (U : ProjectiveFiber M) (W : ProjectiveFiber N) (F : FlatMorphism X Y) :
    ProjectiveHolomorphic (onVarieties M N F) := by
  let _ := U.finite
  let _ := W.finite
  let _ := U.topology
  let _ := W.topology
  let _ := U.charts
  let _ := W.charts
  have := U.variety.manifold
  have := W.variety.manifold
  apply projectiveHolomorphic_of_holomorphic U.variety W.variety
  apply holomorphic_of_differentiable
  exact W.hol.comp (F.ψ.holomorphic.comp U.inv)

/-- The hypothesis in part (ii) that the reference map is algebraic.
The source and target identifications are analytic identifications
with the smooth varieties on which the algebraic actions are given. -/
def IsAlgebraic (M : AlgebraicFiber X) (N : AlgebraicFiber Y)
    (F : FlatMorphism X Y) : Prop :=
  CompatibleFiber M ∧ CompatibleFiber N ∧
  ∃ f : M.P ⟶ N.P, ∀ x, onVarieties M N F x = x ≫ f

theorem equivariant_of_geometric (M : AlgebraicFiber X) (N : AlgebraicFiber Y)
    (F : FlatMorphism X Y) (h : GeometricMap (onVarieties M N F)) :
    JointEquivariant F := by
  let _ := M.group
  let _ := N.group
  intro g y
  let φ := onVarieties M N F
  let C := {p : ComplexPoint M.G × ComplexPoint N.G |
    φ (M.action.onPoints p.1 (M.fiber y)) = N.action.onPoints p.2 (φ (M.fiber y))}
  have hC : ZariskiClosedPairs C :=
    closedFiberEquivarianceLocus M.reduced N.reduced M.smooth N.smooth
      M.action N.action φ h (M.fiber y)
  let D := {p : X.G.Points × Y.G.Points | (M.points p.1,N.points p.2) ∈ C}
  have he (p : X.G.Points × Y.G.Points) : p ∈ D ↔
      F.ψ (X.act p.1 y) = Y.act p.2 (F.ψ y) := by
    change φ (M.action.onPoints (M.points p.1) (M.fiber y)) =
      N.action.onPoints (N.points p.2) (φ (M.fiber y)) ↔ _
    rw [← M.act]
    simp only [φ,onVarieties,Function.comp_apply,Equiv.symm_apply_apply,← N.act,
      N.fiber.injective.eq_iff]
  apply (he (proj₁ X Y g, proj₂ X Y g)).mp
  have hc : zar (pairCoords X.G.coord Y.G.coord) D = D :=
    product_closed M.affine N.affine hC
  rw [← hc]
  intro R hR
  apply g.property R
  rintro _ ⟨γ,rfl⟩
  exact hR (X.ρ γ,Y.ρ γ) ((he _).mpr (F.equivariant γ y))

theorem admissible_of_algebraic (M : AlgebraicFiber X) (N : AlgebraicFiber Y)
    (F : FlatMorphism X Y) (h : IsAlgebraic M N F) : IsAdmissible F :=
  admissible (equivariant_of_geometric M N F (.inl ⟨N.separated,h.2.2⟩))

theorem admissible_of_projective (M : AlgebraicFiber X) (N : AlgebraicFiber Y)
    (U : ProjectiveFiber M) (W : ProjectiveFiber N) (F : FlatMorphism X Y) :
    IsAdmissible F :=
  admissible (equivariant_of_geometric M N F (.inr (projective_map M N U W F)))

theorem admissible_of_linear {n m : ℕ} (a : LinearCoordinates X n)
    (b : LinearCoordinates Y m) (F : FlatMorphism X Y) : IsAdmissible F := by
  apply admissible
  intro g y
  exact (homogeneousTaylorIntertwiners a b F).2 g.val g.property y

/-- Li–Sheng, Proposition 5.23. The group J is the paired closure
itself. Its faithful block presentation identifies the canonical
morphisms with those required by Definition 5.20. The last two
clauses use the given algebraic actions and the standard vector
actions respectively. -/
theorem monodromyAssociatedBundle (F : FlatMorphism X Y) :
    (∀ γ y, F.ψ (X.act (X.ρ γ) y) = Y.act (Y.ρ γ) (F.ψ y)) ∧
    (∀ s y, F.onTotal (X.bracket s y) = Y.bracket s (F.ψ y)) ∧
    TrivialProductUnipotentRadical
      (jointMonodromyClosure X Y : Set (Ambient X Y)) ∧
    (zarClosure (Set.range (fun γ : S.PiOne => (sigma X Y γ).val)) =
      ((auxiliary X Y).subgroup : Set (LinearUnits (auxiliary X Y).n))) ∧
    (IsAdmissible F ↔ JointEquivariant F) ∧
    (JointEquivariant F → CanonicalData F) ∧
    (∀ (M : AlgebraicFiber X) (N : AlgebraicFiber Y),
      (IsAlgebraic M N F → IsAdmissible F) ∧
      (∀ (_ : ProjectiveFiber M) (_ : ProjectiveFiber N), IsAdmissible F)) ∧
    (∀ (_ : StandardGL X) (_ : StandardGL Y), IsAdmissible F) := by
  exact ⟨F.equivariant,F.onTotal_bracket,(joint_monodromy_projections_and_radical X Y).2.2,
    dense_sigma X Y,⟨joint_equivariant,admissible⟩,canonical,
    fun M N => ⟨admissible_of_algebraic M N F,fun U W => admissible_of_projective M N U W F⟩,
    fun a b => admissible_of_linear a.coordinates b.coordinates F⟩

end ComplexFiberBundle.Geometry.FlatBundles.JointAuxiliary
end
