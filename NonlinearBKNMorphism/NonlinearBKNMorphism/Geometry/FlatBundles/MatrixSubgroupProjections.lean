import NonlinearBKNMorphism.Geometry.FlatBundles.AffineProjectionIntersection
import NonlinearBKNMorphism.Geometry.FlatBundles.AdmissibleFlatMorphism

/-!
Li–Sheng, arXiv 2602.13838v3, Proposition 5.23(i).

For the faithful affine matrix coordinates of Definition 5.20, the image
of the Zariski closure of a subgroup under either projection is the
Zariski closure of its image. The argument intersects the projected
closure with its translate and uses the subgroup operations. The inverse
matrix equations ensure that all the affine points produced this way
are genuine invertible linear maps.
-/

noncomputable section

namespace ComplexFiberBundle.Geometry.FlatBundles.AffineCoordinates

open NzLean.NonlinearHarmonicMetrics.Definition520
open scoped BigOperators

variable {I K G H : Type} [Group G] [Group H]

/-- Polynomial affine coordinates with polynomial translations and inversion. -/
structure GroupCoordinates (a : G → I → ℂ) : Prop where
  injective : Function.Injective a
  realized : Realized a
  left : ∀ g : G, PolyMap a a (fun x => g * x)
  right : ∀ g : G, PolyMap a a (fun x => x * g)
  inv : PolyMap a a (fun x => x⁻¹)

variable {a : G → I → ℂ} {b : H → K → ℂ}

private theorem fst_poly (a : G → I → ℂ) (b : H → K → ℂ) :
    PolyMap (pairCoords a b) a Prod.fst :=
  fun i => poly_var (pairCoords a b) (Sum.inl i)

private theorem snd_poly (a : G → I → ℂ) (b : H → K → ℂ) :
    PolyMap (pairCoords a b) b Prod.snd :=
  fun j => poly_var (pairCoords a b) (Sum.inr j)

theorem GroupCoordinates.prod (ha : GroupCoordinates a) (hb : GroupCoordinates b) :
    GroupCoordinates (pairCoords a b) where
  injective := by
    intro p q h
    exact Prod.ext (ha.injective (funext fun i => congrFun h (Sum.inl i)))
      (hb.injective (funext fun j => congrFun h (Sum.inr j)))
  realized := ha.realized.pair hb.realized
  left := by
    intro g i
    cases i with
    | inl i => exact (ha.left g.1 i).comp (fst_poly a b)
    | inr j => exact (hb.left g.2 j).comp (snd_poly a b)
  right := by
    intro g i
    cases i with
    | inl i => exact (ha.right g.1 i).comp (fst_poly a b)
    | inr j => exact (hb.right g.2 j).comp (snd_poly a b)
  inv := by
    intro i
    cases i with
    | inl i => exact (ha.inv i).comp (fst_poly a b)
    | inr j => exact (hb.inv j).comp (snd_poly a b)

def GroupCoordinates.closureSubgroup (ha : GroupCoordinates a) (D : Subgroup G) :
    Subgroup G where
  carrier := zar a (D : Set G)
  one_mem' := subset_zar a (D : Set G) D.one_mem
  mul_mem' := by
    intro x y hx hy
    refine (ha.right y).maps_zar (D := (D : Set G)) (E := (D : Set G)) ?_ hx
    intro d hd
    refine (ha.left d).maps_zar (D := (D : Set G)) (E := (D : Set G)) ?_ hy
    intro e he
    exact subset_zar a (D : Set G) (D.mul_mem hd he)
  inv_mem' := by
    intro x hx
    refine ha.inv.maps_zar (D := (D : Set G)) (E := (D : Set G)) ?_ hx
    intro d hd
    exact subset_zar a (D : Set G) (D.inv_mem hd)

/-- A point of the first projected closure translates the projected
subgroup to a set satisfying exactly the same polynomial equations.
An intersection with that translate gives a lift of the point. -/
theorem project_fst [Finite I] [Finite K] (ha : GroupCoordinates a)
    (hb : GroupCoordinates b) (D : Subgroup (G × H)) :
    Prod.fst '' zar (pairCoords a b) (D : Set (G × H)) =
      zar a (Prod.fst '' (D : Set (G × H))) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    refine (fst_poly a b).maps_zar ?_ hp
    intro d hd
    exact subset_zar a (Prod.fst '' (D : Set (G × H))) ⟨d,hd,rfl⟩
  · intro g hg
    let D₁ := D.map (MonoidHom.fst G H)
    let R := ha.closureSubgroup D₁
    have hgR : g ∈ R := hg
    let t : G × H := (g,1)
    let E := (fun p : G × H => t * p) '' (D : Set (G × H))
    have hs : SameEquations a (Prod.fst '' (D : Set (G × H))) (Prod.fst '' E) := by
      intro f hf
      constructor
      · intro h
        rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
        have hpR : p.1 ∈ R :=
          subset_zar a (D₁ : Set G) (show p.1 ∈ D₁ from ⟨p,hp,rfl⟩)
        exact hf.zero_on h (R.mul_mem hgR hpR)
      · intro h x hx
        have hh : ∀ y ∈ Prod.fst '' (D : Set (G × H)), f (g * y) = 0 := by
          rintro _ ⟨p,hp,rfl⟩
          exact h _ ⟨t * p,⟨p,hp,rfl⟩,rfl⟩
        have hxR : x ∈ R := subset_zar a (D₁ : Set G) hx
        have hz : f (g * (g⁻¹ * x)) = 0 :=
          (hf.comp (ha.left g)).zero_on hh (R.mul_mem (R.inv_mem hgR) hxR)
        rwa [← mul_assoc, mul_inv_cancel, one_mul] at hz
    obtain ⟨p,hp,q,hq,he⟩ := intersect_projected_closures
      ha.realized hb.realized ha.injective (D : Set (G × H)) E ⟨1,D.one_mem⟩ hs
    let J := (ha.prod hb).closureSubgroup D
    have htq : t⁻¹ * q ∈ J := by
      change t⁻¹ * q ∈ zar (pairCoords a b) (D : Set (G × H))
      refine ((ha.prod hb).left t⁻¹).maps_zar (D := E) ?_ hq
      rintro _ ⟨r,hr,rfl⟩
      simp only [← mul_assoc, inv_mul_cancel, one_mul]
      exact subset_zar (pairCoords a b) (D : Set (G × H)) hr
    refine ⟨p * (t⁻¹ * q)⁻¹,J.mul_mem hp (J.inv_mem htq),?_⟩
    change p.1 * (g⁻¹ * q.1)⁻¹ = g
    rw [he, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]

private theorem swap_poly (a : G → I → ℂ) (b : H → K → ℂ) :
    PolyMap (pairCoords a b) (pairCoords b a) Prod.swap := by
  rintro (j | i)
  · exact poly_var (pairCoords a b) (Sum.inr j)
  · exact poly_var (pairCoords a b) (Sum.inl i)

private theorem swap_zar (a : G → I → ℂ) (b : H → K → ℂ) (S : Set (G × H)) :
    Prod.swap '' zar (pairCoords a b) S = zar (pairCoords b a) (Prod.swap '' S) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    refine (swap_poly a b).maps_zar ?_ hp
    intro q hq
    exact subset_zar (pairCoords b a) (Prod.swap '' S) ⟨q,hq,rfl⟩
  · intro p hp
    refine ⟨p.swap,?_,rfl⟩
    refine (swap_poly b a).maps_zar ?_ hp
    rintro _ ⟨q,hq,rfl⟩
    exact subset_zar (pairCoords a b) S hq

theorem project_snd [Finite I] [Finite K] (ha : GroupCoordinates a)
    (hb : GroupCoordinates b) (D : Subgroup (G × H)) :
    Prod.snd '' zar (pairCoords a b) (D : Set (G × H)) =
      zar b (Prod.snd '' (D : Set (G × H))) := by
  let s : G × H →* H × G :=
    { toFun := Prod.swap
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have h := project_fst hb ha (D.map s)
  change Prod.fst '' zar (pairCoords b a) (Prod.swap '' (D : Set (G × H))) =
    zar b (Prod.fst '' (Prod.swap '' (D : Set (G × H)))) at h
  rw [← swap_zar a b] at h
  simp only [Set.image_image] at h
  exact h

private def standardColumn {n : ℕ} (j : Fin n) : Fin n → ℂ :=
  fun i => if i = j then 1 else 0

private theorem sum_columns {n : ℕ} (x : Fin n → ℂ) :
    (∑ j : Fin n, x j • standardColumn j) = x := by
  funext i
  simp [Finset.sum_apply, standardColumn, Pi.smul_apply, smul_eq_mul, mul_ite]

private theorem column_ext {n : ℕ} {A B : Module.End ℂ (Fin n → ℂ)}
    (h : ∀ j, A (standardColumn j) = B (standardColumn j)) : A = B := by
  apply LinearMap.ext
  intro x
  have e : A (∑ j : Fin n, x j • standardColumn j) =
      B (∑ j : Fin n, x j • standardColumn j) := by
    simp only [map_sum, map_smul, h]
  rwa [sum_columns] at e

private def readMatrix {n : ℕ} (v : Slot n → ℂ) (b : Bool) :
    Module.End ℂ (Fin n → ℂ) where
  toFun x i := ∑ k : Fin n, x k * v (b,i,k)
  map_add' x y := by
    funext i
    change (∑ k : Fin n, (x k + y k) * v (b,i,k)) =
      (∑ k : Fin n, x k * v (b,i,k)) + ∑ k : Fin n, y k * v (b,i,k)
    simp only [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by
    funext i
    change (∑ k : Fin n, (r * x k) * v (b,i,k)) =
      r * (∑ k : Fin n, x k * v (b,i,k))
    simp only [mul_assoc, Finset.mul_sum]

private theorem read_column {n : ℕ} (v : Slot n → ℂ) (b : Bool) (i j : Fin n) :
    readMatrix v b (standardColumn j) i = v (b,i,j) := by
  change (∑ k : Fin n, (if k = j then (1 : ℂ) else 0) * v (b,i,k)) = _
  simp [ite_mul]

private theorem read_entries {n : ℕ} (g : LinearUnits n) (b : Bool) :
    readMatrix (entries g) b = (if b then g.val else (g⁻¹).val) := by
  apply column_ext
  intro j
  funext i
  exact read_column (entries g) b i j

/-- Both inverse equations are polynomial. Consequently an affine point
satisfying every equation of GL gives a pair of mutually inverse maps. -/
private theorem entries_realized (n : ℕ) : Realized (entries (n := n)) := by
  intro v hv
  have inverse (s t : Bool) (h : ∀ g : LinearUnits n,
      readMatrix (entries g) s * readMatrix (entries g) t = 1) :
      readMatrix v s * readMatrix v t = 1 := by
    apply column_ext
    intro j
    funext i
    let f : (Slot n → ℂ) → ℂ := fun z =>
      (readMatrix z s * readMatrix z t) (standardColumn j) i
    have formula (z : Slot n → ℂ) : f z = ∑ k : Fin n, z (t,k,j) * z (s,i,k) := by
      change (∑ k : Fin n, readMatrix z t (standardColumn j) k * z (s,i,k)) = _
      simp only [read_column]
    let c : (Slot n → ℂ) → Slot n → ℂ := id
    have hf : IsPoly c f := by
      rw [show f = (fun z : Slot n → ℂ => ∑ k : Fin n, z (t,k,j) * z (s,i,k))
        from funext formula]
      exact poly_sum (a := c)
        (fun (k : Fin n) (z : Slot n → ℂ) => z (t,k,j) * z (s,i,k))
        (fun k => (poly_var c (t,k,j)).mul (poly_var c (s,i,k)))
    obtain ⟨p,hp⟩ := hf.sub (poly_const c (standardColumn j i))
    have hp' (z : Slot n → ℂ) : MvPolynomial.eval z p = f z - standardColumn j i := hp z
    change f v = standardColumn j i
    apply sub_eq_zero.mp
    rw [← hp' v]
    refine hv p ?_
    intro g _
    rw [hp']
    change (readMatrix (entries g) s * readMatrix (entries g) t)
      (standardColumn j) i - standardColumn j i = 0
    rw [h g]
    exact sub_self _
  have hab : readMatrix v true * readMatrix v false = 1 := by
    apply inverse
    intro g
    rw [read_entries, read_entries]
    exact g.val_inv
  have hba : readMatrix v false * readMatrix v true = 1 := by
    apply inverse
    intro g
    rw [read_entries, read_entries]
    exact g.inv_val
  let g : LinearUnits n := ⟨readMatrix v true,readMatrix v false,hab,hba⟩
  refine ⟨g,?_⟩
  funext k
  rcases k with ⟨s,i,j⟩
  cases s
  · exact read_column v false i j
  · exact read_column v true i j

private theorem entry_mul {n : ℕ} (g h : LinearUnits n) (i j : Fin n) :
    entries (g * h) (true,i,j) =
      ∑ k : Fin n, entries h (true,k,j) * entries g (true,i,k) := by
  have hg : readMatrix (entries g) true = g.val := read_entries g true
  exact congrArg (fun A : Module.End ℂ (Fin n → ℂ) => A (h.val (standardColumn j)) i) hg.symm

private theorem entry_mul_inverse {n : ℕ} (g h : LinearUnits n) (i j : Fin n) :
    entries (g * h) (false,i,j) =
      ∑ k : Fin n, entries g (false,k,j) * entries h (false,i,k) := by
  change entries ((g * h)⁻¹) (true,i,j) = _
  rw [mul_inv_rev]
  exact entry_mul (h⁻¹) (g⁻¹) i j

private theorem poly_product {X : Type} {n : ℕ} {c : X → I → ℂ}
    {f g : X → LinearUnits n} (hf : PolyMap c entries f) (hg : PolyMap c entries g) :
    PolyMap c entries (fun x => f x * g x) := by
  rintro ⟨b,i,j⟩
  cases b
  · simp only [entry_mul_inverse]
    exact poly_sum (a := c) (fun (k : Fin n) (x : X) =>
      entries (f x) (false,k,j) * entries (g x) (false,i,k))
      (fun k => (hf (false,k,j)).mul (hg (false,i,k)))
  · simp only [entry_mul]
    exact poly_sum (a := c) (fun (k : Fin n) (x : X) =>
      entries (g x) (true,k,j) * entries (f x) (true,i,k))
      (fun k => (hg (true,k,j)).mul (hf (true,i,k)))

theorem linearUnitCoordinates (n : ℕ) : GroupCoordinates (entries (n := n)) where
  injective := by
    intro g h e
    apply Units.ext
    apply column_ext
    intro j
    funext i
    exact congrFun e (true,i,j)
  realized := entries_realized n
  left := by
    intro g
    exact poly_product (c := entries (n := n)) (f := fun _ : LinearUnits n => g) (g := id)
      (fun i => poly_const _ (entries g i)) (fun i => poly_var _ i)
  right := by
    intro g
    exact poly_product (c := entries (n := n)) (f := id) (g := fun _ : LinearUnits n => g)
      (fun i => poly_var _ i) (fun i => poly_const _ (entries g i))
  inv := by
    rintro ⟨b,i,j⟩
    cases b
    · change IsPoly (entries (n := n)) (fun g => entries ((g⁻¹)⁻¹) (true,i,j))
      simp only [inv_inv]
      exact poly_var (entries (n := n)) (true,i,j)
    · exact poly_var (entries (n := n)) (false,i,j)

/-- Affine product coordinates, retaining the inverse entries of both factors. -/
def productEntries {n m : ℕ} : LinearUnits n × LinearUnits m → (Slot n ⊕ Slot m) → ℂ :=
  pairCoords (entries (n := n)) (entries (n := m))

def productZarClosure {n m : ℕ} (D : Set (LinearUnits n × LinearUnits m)) :
    Set (LinearUnits n × LinearUnits m) := zar productEntries D

def productClosureSubgroup {n m : ℕ} (D : Subgroup (LinearUnits n × LinearUnits m)) :
    Subgroup (LinearUnits n × LinearUnits m) :=
  ((linearUnitCoordinates n).prod (linearUnitCoordinates m)).closureSubgroup D

/-- The two coordinate instances of algebraic image commuting with subgroup
closure, expressed directly in the affine presentation of Definition 5.20. -/
theorem matrix_subgroup_projections {n m : ℕ} (D : Subgroup (LinearUnits n × LinearUnits m)) :
    Prod.fst '' productZarClosure (D : Set (LinearUnits n × LinearUnits m)) =
      zarClosure (Prod.fst '' (D : Set (LinearUnits n × LinearUnits m))) ∧
    Prod.snd '' productZarClosure (D : Set (LinearUnits n × LinearUnits m)) =
      zarClosure (Prod.snd '' (D : Set (LinearUnits n × LinearUnits m))) :=
  ⟨project_fst (linearUnitCoordinates n) (linearUnitCoordinates m) D,
   project_snd (linearUnitCoordinates n) (linearUnitCoordinates m) D⟩

end ComplexFiberBundle.Geometry.FlatBundles.AffineCoordinates

end