import MirrorResidue
namespace Mirror
def Rule (x : ℕ → Bool) := ∀ n, x (3*n) = x (2*n) ∧
  x (3*n+1) = x (2*n+1) ∧ x (3*n+2) = !(x (2*n+1))

variable {x : ℕ → Bool}
theorem aligned (h : Rule x) (k : ℕ) :
    ∃ j, 2^k ∣ j ∧ x j = true ∧ x (j+1) = true := by
  let p := 2^k
  have hp : 0 < p := by unfold p; positivity
  have hc : p.Coprime 3 := Nat.Coprime.pow_left _ (by decide : Nat.Coprime 2 3)
  obtain ⟨t,ht⟩ := (onto hp (hc.mul_right hc) 2).surjective ⟨0,hp⟩
  have dv : p ∣ 9*t.val+2 := Nat.dvd_of_mod_eq_zero (congrArg Fin.val ht)
  let y : Vec := fun i => if x i then 1 else -1
  have hy : Fixed y := by
    intro i
    obtain ⟨u,v,w⟩ := h i
    simp only [y,u,v,w]
    cases x (2*i+1) <;> simp
  have sqr (i : ℕ) : y i ^ 2 = 1 := by unfold y; split <;> norm_num
  have r : 4*t.val+1 < 4*p := by omega
  obtain ⟨i,hi,ne⟩ := hit hy sqr (show 1 < 4*p by omega)
    (Nat.Coprime.mul_left (by decide) hc) r
  let u := t.val+p*(i/(4*p))
  have id : 4*u+1 = i := by
    have m := Nat.mod_add_div i (4*p)
    rw [hi] at m
    unfold u
    exact Eq.trans (by ring) m
  have z : x (4*u+1) = false := by
    rw [id]
    cases e : x i
    · rfl
    · exact False.elim (ne (by simp [y,e]))
  refine ⟨9*u+2,?_,?_,?_⟩
  · change p ∣ 9*u+2
    rw [show 9*u+2 = 9*t.val+2 + p*(9*(i/(4*p))) by unfold u; ring]
    exact dvd_add dv (dvd_mul_right _ _)
  · rw [show 9*u+2=3*(3*u)+2 by omega,(h _).2.2,
      show 2*(3*u)+1=3*(2*u)+1 by omega,(h _).2.1,show 2*(2*u)+1=4*u+1 by omega,z]
    rfl
  · rw [show 9*u+2+1=3*(3*u+1) by omega,(h _).1,
      show 2*(3*u+1)=3*(2*u)+2 by omega,(h _).2.2,show 2*(2*u)+1=4*u+1 by omega,z]
    rfl

theorem mirrorStart (h : Rule x) (x0 : x 0 = false) (x1 : x 1 = false) (n k : ℕ) :
    ∃ j, 2^k ∣ j ∧ ∀ i < n+2, x (j+i) = !x i := by
  induction n generalizing k with
  | zero =>
    obtain ⟨j,d,a,b⟩ := aligned h k
    refine ⟨j,d,?_⟩
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with e|e <;> simp [e,x0,x1,a,b]
  | succ n ih =>
    obtain ⟨j,d,e⟩ := ih (k+1)
    rw [pow_succ] at d
    obtain ⟨s,rfl⟩ := d
    let u := 2^k*s
    have f (a : ℕ) (ha : a < n+2) : x (2*u+a) = !x a := by
      rw [show 2*u=2^k*2*s by unfold u;ring]
      exact e a ha
    refine ⟨3*u,?_,?_⟩
    · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    intro i hi
    let t := i/3
    have l : 3*t ≤ i ∧ i ≤ 3*t+2 := by unfold t;omega
    rcases (show i=3*t ∨ i=3*t+1 ∨ i=3*t+2 by omega) with a|a|a
    · rw [a,← Nat.mul_add,(h _).1,(h t).1,Nat.mul_add,f _ (by omega)]
    · rw [a,show 3*u+(3*t+1)=3*(u+t)+1 by omega,(h _).2.1,(h t).2.1,
        show 2*(u+t)+1=2*u+(2*t+1) by omega,f _ (by omega)]
    · rw [a,show 3*u+(3*t+2)=3*(u+t)+2 by omega,(h _).2.2,(h t).2.2,
        show 2*(u+t)+1=2*u+(2*t+1) by omega,f _ (by omega)]
end Mirror
