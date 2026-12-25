Require Import Reals.
Require Import Strings.String.
Require Import Lists.List.
Require Import Coquelicot.Complex.
Require Import Coq.Init.Datatypes.
From Coq Require Import Bool.Bool.
From Coq Require Import Lia.
From Coq Require Import Init.Nat.


Require Import Psatz.
Require Import Reals.
From Quan Require Export VecSet.
From Quan Require Export Matrix.
From Quan Require Export Quantum.
From Quan Require Export Complex.
From Quan Require VectorStates.


(*In this file, we define the notion of the basis vector and provide some useful lemmas.*)


(*Basis Vector : 
Two parameters, n and i of type "nat", 
represent the basis vector ∣i⟩ in an n-dimensional space.*)
Definition Base_vec(n:nat) (i:nat): Vector n := 
    fun x y => match x, y with 
            | j, 0 => if j=?i then C1 else C0
            | _, _ => C0
            end.

(*Notations for basis vectors*)
Notation "∣ i ⟩_ n " := (Base_vec n i) (at level 0) :matrix_scope.
Notation "⟨ i ∣_ n " := (adjoint (Base_vec n i)) (at level 0) :matrix_scope.

(*Well-formedness of basis vectors*)
Local Open Scope nat_scope.
Lemma WF_base: forall n i, i < n -> WF_Matrix (∣ i ⟩_ n) .
Proof. intros. 
     unfold WF_Matrix. intros; unfold Base_vec; destruct y; try reflexivity. 
     assert(x<>i). lia. apply Nat.eqb_neq in H1. rewrite H1. reflexivity.
Qed.
#[export]Hint Resolve WF_base: wf_db.

(**Some definitions of type "Base_vec" are equivalent to those in the Quantum library.**)

(*The "qubit0" denotes the state ∣0⟩ as defined in QuantumLib.
We prove that our definition "Base_vec 2 0" is equivalent to qubit0; 
the case for qubit1 is analogous. *)
Lemma base_qubit0: Base_vec 2 0= qubit0. Proof. unfold Base_vec. solve_matrix. Qed. 
Lemma  base_qubit1: Base_vec 2 1= qubit1. Proof. unfold Base_vec. solve_matrix. Qed. 
#[export] Hint Rewrite @norm_scale @base_qubit0 @base_qubit1  using (auto 100 with wf_db) : M_db.


(*∣ 0 ⟩_ 1 is the 1×1 identity scalar.*)
Lemma base_I: ((∣ 0 ⟩_ 1)= I 1).
Proof. prep_matrix_equality. 
unfold Base_vec. unfold I.
destruct  x.
destruct y. simpl. reflexivity.
simpl. reflexivity. 
destruct y. simpl. reflexivity.
simpl.    assert((S x <? 1)=false).
rewrite Nat.ltb_ge. lia. rewrite H.
bdestruct (x=?y); simpl; reflexivity.
Qed.

Lemma Lt_n_i: forall n i , i<n -> i<?n=true.
Proof. induction n; destruct i. lia. lia.  intuition.
intros. simpl. intros. apply IHn. lia. 
Qed.

Lemma base_e_i: forall n i, i < n -> ∣ i ⟩_ n = @e_i n i.
Proof. intros. prep_matrix_equality. 
       destruct x; destruct y; unfold e_i; simpl;
       destruct i.
       { rewrite Lt_n_i.  reflexivity.  assumption. }
       { rewrite Lt_n_i. reflexivity. lia.  }
       { rewrite Lt_n_i. reflexivity. lia. }  
       { rewrite Lt_n_i. reflexivity. lia. }
       simpl. reflexivity.
       bdestruct (x =? i). destruct H0.
       { rewrite Lt_n_i.  reflexivity.  assumption. }
       simpl.
       reflexivity.
       simpl. reflexivity.
       bdestruct (x =? i). destruct H0.
       { rewrite Lt_n_i.  reflexivity.  assumption.  }
       simpl. reflexivity.      
Qed.


Lemma base_basis_vector : forall n i,
  Base_vec n i = VectorStates.basis_vector n i.
Proof.
  intros n i. prep_matrix_equality.
  unfold Base_vec, VectorStates.basis_vector.
  destruct y; destruct (x =? i); reflexivity.
Qed.

(** Some properties of basis vectors. **)


(*|i⟩_j : the j-th component of the basis vector |i⟩.
This component equals 1 if j = i and 0 otherwise.*)
Lemma  base1: forall (n i x:nat), x = i -> ∣ i ⟩_ n x 0= C1.
Proof. intros. simpl Base_vec. bdestruct (x=?i).
reflexivity. lia.   
Qed.

Lemma  base0: forall (n i x:nat), x <> i -> ∣ i ⟩_ n x 0= C0.
Proof. intros. simpl Base_vec. bdestruct (x=?i). unfold not in H. intuition.
reflexivity.   
Qed.

(*Any vector can be expressed as a linear combination of the basis vectors.*)
Lemma base_decom{ n:nat}: forall (v:Vector n),
WF_Matrix v ->
v= big_sum (fun i:nat=> (v i 0) .* (∣ i ⟩_ n)) n.
Proof. intros. prep_matrix_equality.
       unfold WF_Matrix in *.
       destruct y.
       assert(x< n \/ x >= n). lia. 
       destruct H0.
       rewrite Msum_Csum.
       rewrite (big_sum_unique  (v x 0)).
       reflexivity.
       exists x.
       split. intuition. 
       split. unfold scale. 
       rewrite base1. rewrite Cmult_1_r.
       reflexivity. reflexivity.
       intros. unfold scale.
       rewrite base0. rewrite Cmult_0_r.
       reflexivity. assumption.
       rewrite H.
       rewrite Msum_Csum.
       rewrite big_sum_0_bounded.
       reflexivity.
       intros.
       unfold scale.
       assert(WF_Matrix (Base_vec n x0)).
       auto_wf. unfold WF_Matrix in H2.
       rewrite H2. rewrite Cmult_0_r. reflexivity.
       left. 
       intuition.
       left. intuition.
       rewrite H.  
       rewrite Msum_Csum.
       rewrite big_sum_0_bounded.
       reflexivity.
       intros.
       unfold scale.
       assert(WF_Matrix (Base_vec n x0)).
       auto_wf. unfold WF_Matrix in H1.
       rewrite H1. rewrite Cmult_0_r. reflexivity.
       right. 
       intuition.
       right. intuition.     
Qed.



Lemma Neq_i_j: forall i j,  i <> j -> i =? j=false.
Proof. 
 induction i; induction j. lia. simpl. reflexivity.
 simpl. reflexivity. simpl. intros.   apply IHi. lia. 
Qed.


(*A complex number c corresponds to the 1×1 vector.*)
Definition c_to_Vector1 (c: C): Vector 1 :=  c .* I 1.
Coercion c_to_Vector1 : C >-> Vector .

Local Open Scope nat_scope.
Lemma c_to_Vector1_refl:forall c, (c_to_Vector1 c) 0 0= c.
Proof. intros. unfold c_to_Vector1. unfold scale.
       unfold I. simpl. Csimpl .   reflexivity. Qed.

(* Well-formedness of c_to_Vector1. *)
Lemma WF_c_to_Vector1: forall c, WF_Matrix (c_to_Vector1 c).
Proof. intros. unfold c_to_Vector1. auto_wf. Qed.
#[export] Hint Resolve WF_c_to_Vector1 : wf_db.

#[export] Hint Rewrite Rinv_l Rinv_1 : R_db.

Lemma matrix_0_0:forall c, (c .* I 1) 0 0= c.
Proof. intros. rewrite Mscale_1_r.  simpl. reflexivity. Qed.

Lemma matrix_0_0_rev:forall (x: Vector 1), 
WF_Matrix x-> (x  0 0) .* I 1= x.
Proof. 
       intros.   assert(WF_Matrix (x 0 0 .* I 1)).
       apply WF_scale. apply WF_I.   prep_matrix_equality. bdestruct (x0=?0).
       bdestruct (y=?0). rewrite H2. rewrite H1. unfold scale.
       unfold I.  simpl. rewrite Cmult_1_r. reflexivity.
       rewrite H1. unfold WF_Matrix in *.   
       rewrite (H _ y).   rewrite (H0 _ y). reflexivity.
       right. lia. right. lia.  unfold WF_Matrix in *.    
       rewrite (H _ y).   rewrite (H0 _ y). reflexivity.
       left. lia. left. lia.
Qed.     


Local Open Scope nat_scope.
Lemma  big_sum_i: forall (f:nat-> C) (n i:nat), 
(forall y, y <> i -> f y = C0)-> ( i < n -> big_sum f n= f i).
Proof.  intros. apply big_sum_unique. exists i. auto. Qed.


(*Some properties regarding the left or right multiplication of basis vectors.*)

Local Open Scope C_scope.
Lemma base_inner_r: forall (n i:nat) (V:Vector n),
 WF_Matrix V-> i< n -> V† × ∣ i ⟩_ n =(V i 0)^* .* I 1.
Proof. intros.   prep_matrix_equality.  
      bdestruct (y=?0).  unfold Mmult. rewrite H1. 
      assert( (Σ
      (fun y0 : nat =>
       ((V) † x y0 * ∣ i ⟩_ n y0 0)%C)
      n )= ((V) † x  i) * (∣ i ⟩_ n i 0)%C).
      try rewrite (big_sum_i (fun y0 : nat =>
      (V) † x y0 * ∣ i ⟩_ n y0 0) n i). 
      reflexivity.  intros. simpl. unfold not in H1.  bdestruct (y0=?i).
      intuition. intuition. rewrite Cmult_0_r. reflexivity. assumption.
      rewrite H2. simpl. bdestruct (i=?i).  rewrite Cmult_1_r.
      destruct x. 
      rewrite  matrix_0_0. unfold adjoint.  reflexivity. 
      assert (WF_Matrix V †). apply WF_adjoint. assumption.
      assert (WF_Matrix ((V i 0) ^* .* I 1)). apply WF_scale. apply WF_I.
      unfold WF_Matrix in H4. 
      unfold WF_Matrix in H5. rewrite H4. rewrite H5. reflexivity.
      intuition. intuition. intuition. 
      assert (WF_Matrix ((V i 0) ^* .* I 1)). apply WF_scale. apply WF_I.
      assert (WF_Matrix ((V) † × ∣ i ⟩_ n)). apply WF_mult. apply WF_adjoint. assumption.
      apply WF_base. apply H0. unfold WF_Matrix in H2. 
      unfold WF_Matrix in H3. intuition. rewrite H2. rewrite H3. reflexivity.
      right. intuition. right. intuition.
Qed.

Lemma base_inner_l: forall (n i:nat) (V:Vector n), 
WF_Matrix V -> i< n -> (∣ i ⟩_ n)† ×  V =(V i 0) .* I 1.
Proof. intros. assert(V† × ∣ i ⟩_ n=(V i 0)^* .* I 1). 
apply base_inner_r. assumption. assumption.
apply Madjoint_simplify in H1.  rewrite Mmult_adjoint in H1.
rewrite Mscale_adj in H1. rewrite adjoint_involutive in H1.
rewrite id_adjoint_eq in H1. rewrite Cconj_involutive in H1.
assumption.
Qed.


Lemma C1_Conj: Coquelicot.Complex.Cconj C1=C1.
Proof. 
unfold Coquelicot.Complex.Cconj.  unfold C1. simpl. rewrite Ropp_0. reflexivity.
Qed.
      
Lemma C0_Conj: Coquelicot.Complex.Cconj C0=C0.
Proof. 
    unfold Coquelicot.Complex.Cconj.  simpl. rewrite Ropp_0. reflexivity.
Qed.   

(*The diagonal element in the i-th row and i-th column of the matrix: ⟨i|A|i⟩ = Aᵢᵢ.*)
Lemma base_inner_M{n:nat}: forall (M: Square n) (i:nat), 
  WF_Matrix M-> 
  i<n -> (∣ i ⟩_ n)† × M × (∣ i ⟩_ n) = (M i i) .* I 1.
Proof . intros. prep_matrix_equality.
    assert ((∣ i ⟩_ n) † × M = (M † × (∣ i ⟩_ n) )†).
    rewrite Mmult_adjoint. rewrite adjoint_involutive.
    reflexivity. rewrite H1.
    rewrite base_inner_r.  
    unfold Mmult. 
    assert(Σ  (fun y0 : nat => (M) † i y0 * ∣ i ⟩_ n y0 0) n = (M) † i i * ∣ i ⟩_ n i 0 ).
    apply (big_sum_i (fun y0 : nat =>  (M) † i y0 * ∣ i ⟩_ n y0 0) n i). 
      intros. simpl. unfold not in H1.  bdestruct (y0=?i).
      intuition. rewrite Cmult_0_r. reflexivity.
      intuition. rewrite H2. 
      unfold adjoint. rewrite Cmult_conj. 
      rewrite Cconj_involutive.
      simpl Base_vec. bdestruct(i=?i). 
      rewrite C1_Conj.
      rewrite Cmult_1_r. 
      reflexivity.
      intuition.
      apply WF_mult. apply WF_adjoint. assumption.
      apply WF_base.
      assumption.
      intuition.
  Qed.

  Lemma big_sum_Mscale_r : forall (n : nat) (M: Square n) (f:nat->C) n', 
  big_sum f n' .*  M = big_sum (fun x => f x .* M) n'.
  Proof. intros. induction n'.
     simpl. rewrite Mscale_0_l. reflexivity.
     simpl. rewrite Mscale_plus_distr_l.
     rewrite IHn'. reflexivity.
  Qed.

(*The trace of A is defined as ∑ᵢ ⟨i|A|i⟩, 
which equals the sum of the diagonal elements of A.*)
Lemma  trace_base:forall (n:nat) (M:Square n),
WF_Matrix M-> big_sum (fun i:nat => (∣ i ⟩_ n)† × M × (∣ i ⟩_ n)) n  = (trace M).
Proof. intros. remember ((fun i : nat => (M i i) .* I 1)).
rewrite (big_sum_eq_bounded _ m _). 
rewrite Heqm. unfold trace. unfold c_to_Vector1.
rewrite big_sum_Mscale_r.  reflexivity. 
intros. rewrite base_inner_M. rewrite Heqm. reflexivity. 
apply H. assumption.
Qed.

(**The properties of the standard orthogonal basis:
orthogonality and normalization.**)

(*orthogonality*)
Lemma base_inner_0{n:nat}:forall i j :nat,
i<>j-> i<n -> j<n->
(⟨ i ∣_ (n) × ∣ j ⟩_ (n))= C0.
Proof. intros. rewrite base_inner_l. simpl.
       rewrite Neq_i_j. reflexivity.
       assumption. auto_wf. assumption. 
Qed.

(* for any i, ⟨i|i⟩ = 1 *)
Lemma base_inner_1: forall i n,
(i<n)%nat->
⟨ i ∣_ (n) × ∣ i ⟩_ (n) = C1.
Proof. intros. rewrite base_inner_l. simpl.
       bdestruct (i=?i). unfold c_to_Vector1.  rewrite Mscale_1_l.
       reflexivity. lia. auto_wf. assumption. 
Qed.

Lemma inner_trace'{n:nat}: forall (x x0: Vector n), 
trace ((x0) † × x)= inner_product x0 x.
Proof. intros. unfold trace. unfold inner_product.
      simpl. rewrite Cplus_0_l. reflexivity. 
Qed.

(* The trace of one-dimensional identity matrix is C1 *)
Lemma  trace_I: trace (I 1) = C1.
Proof. unfold trace. simpl.  
      unfold I. simpl. rewrite Cplus_0_l.
      reflexivity.
Qed.

(*Normalization: ‖|i⟩‖ = 1*)
Local Open Scope R_scope.
Lemma norm_base_1: forall n x, (x<n)%nat ->norm (∣ x ⟩_ (n))=1 .
Proof. intros.  unfold norm.   rewrite <-inner_trace'. rewrite base_inner_1.
       unfold c_to_Vector1. Msimpl. 
       rewrite trace_I. simpl. rewrite sqrt_1. reflexivity. assumption.
Qed.


(*------------------------------------------------*)

Local Open Scope nat_scope.
Lemma nat_eq_mod_div: forall a b c, a=b <-> 
(a / c = b/c) /\ (a mod c = b mod c) .
Proof. intros. intuition. 
       rewrite (Nat.div_mod_eq a c).
       rewrite (Nat.div_mod_eq b c).
       rewrite H0. rewrite H1. reflexivity.
Qed.   

Lemma nat_neq_mod_div: forall a b c, a<>b <-> 
(a / c <> b/c) \/ (a mod c <> b mod c) .
Proof. intros. split. intros. 
       unfold not in *.
       apply Classical_Prop.not_and_or.
       unfold not. intros. rewrite <-nat_eq_mod_div in H0.
       intuition.
       intros.  unfold not. intros.
       rewrite (nat_eq_mod_div  _ _ c) in H0.
       destruct H. intuition.
       intuition.
Qed.


(**Some properties regarding the tensor product of basis vectors**)

(*|i⟩^{m×n} = |i / n⟩^m ⊗ |i % n⟩^n,
where |i / n⟩^m is m-dimensional and |i % n⟩^n is n-dimensional.*)
Lemma base_kron: forall x m n,
∣ x / n ⟩_ (m) ⊗ ∣ x mod n ⟩_ (n) =
Base_vec (m*n) x.
Proof. intros.
prep_matrix_equality.
       unfold kron.
       destruct y.
       simpl. 
       bdestruct (x0=?x).
       subst.
       assert((x / n =? x / n) = true ).
       rewrite Nat.eqb_eq. reflexivity.
       rewrite H. clear H. 
       assert((x mod n =? x mod n) = true ).
       rewrite Nat.eqb_eq. reflexivity.
       rewrite H.
       apply Cmult_1_l.
       rewrite (nat_neq_mod_div _ _ n) in H.
       destruct H. 
       apply Neq_i_j in H.
       rewrite H. rewrite Cmult_0_l.
       reflexivity.
       apply Neq_i_j in H.
       rewrite H. rewrite Cmult_0_r.
       reflexivity.
       rewrite Nat.div_1_r.
       simpl. rewrite Cmult_0_l.
       reflexivity. 
Qed.




Local Open Scope nat_scope.
Lemma base_3:forall n x,
x>=n-> x< 2*n-> (x / n) = 1.
Proof. intros.  
       symmetry. 
       apply (Nat.div_unique x n 1 (x-n)).
       apply Nat.lt_le_trans with (2 * n - n).
       simpl. lia. simpl. lia. lia.
Qed.

Lemma base_4:forall n x,
x>=n-> x< 2*n->
(x mod n) = x - n .
Proof. intros. symmetry. 
       apply (Nat.mod_unique x n 1 (x-n)).
        lia. lia.   
Qed.

(* |0⟩ ⊗ |𝑖⟩^{2𝑛} = |𝑖⟩^{2^(𝑛+1)} *)
Lemma qubit0_base_kron:forall n i,
i<(2^n)->
kron (∣ 0 ⟩_ 2) (∣ i ⟩_ (2^n)) = (∣ i ⟩_ (2^(n+1))).
Proof. intros. prep_matrix_equality. unfold kron.
       rewrite Nat.div_1_r. rewrite Nat.mod_1_r.
       bdestruct (x<?(2^n)).
       rewrite Nat.div_small. rewrite Nat.mod_small. 
       destruct y. simpl. rewrite Cmult_1_l.
       reflexivity. 
       simpl. rewrite Cmult_0_l. reflexivity.
       assumption. assumption.
       bdestruct (x<?(2^(n+1))).
       rewrite base_3. rewrite base_4.
       destruct y. simpl. rewrite Cmult_0_l.
       bdestruct (x=? i). destruct H2. lia. reflexivity.
       simpl. rewrite Cmult_0_l. reflexivity.
       assumption. assert(2 ^ (n + 1)=2 * 2 ^ n). 
      rewrite Nat.pow_add_r. rewrite Nat.mul_comm.
      f_equal.  rewrite <-H2. assumption.
      assumption. assert(2 ^ (n + 1)=2 * 2 ^ n). 
      rewrite Nat.pow_add_r. rewrite Nat.mul_comm.
      f_equal.  rewrite <-H2. assumption.
      unfold Base_vec.
      simpl. destruct y. bdestruct (x=?i).
      destruct H2. lia. 
      assert(x/2^n >= 2^n / 2^n). 
      apply Nat.div_le_mono. lia. lia.
      rewrite Nat.div_same in H3. 
      bdestruct (x / 2 ^ n =? 0). rewrite H4 in *.
      lia. rewrite Cmult_0_l. reflexivity. lia.
      rewrite Cmult_0_l. reflexivity.  
Qed.

(*|1⟩ ⊗ |𝑖⟩^{2𝑛}= |𝑖 + 2𝑛 ⟩^{2^(𝑛+1)}*)
Lemma qubit1_base_kron:forall n i,
i<(2^n)->
kron (∣ 1 ⟩_ 2) (∣ i ⟩_ (2^n)) = (∣ i+2^n ⟩_ (2^(n+1))).
Proof. intros. prep_matrix_equality. unfold kron.
       rewrite Nat.div_1_r. rewrite Nat.mod_1_r.
       bdestruct (x<?(2^n)).
       rewrite Nat.div_small. rewrite Nat.mod_small. 
       destruct y. simpl. rewrite Cmult_0_l.
       bdestruct (x =? i + 2 ^ n). rewrite H1 in *.
       lia. reflexivity.
       simpl. rewrite Cmult_0_l. reflexivity.
       assumption. assumption.
       bdestruct (x<?(2^(n+1))).
       rewrite base_3. rewrite base_4.
       destruct y. simpl. rewrite Cmult_1_l.
       bdestruct (x - 2 ^ n =? i). 
       rewrite <-H2. rewrite Nat.sub_add. 
       rewrite Nat.eqb_refl. reflexivity. lia.
       bdestruct (x =? i + 2 ^ n). rewrite H3 in *.
       lia. reflexivity.
       simpl. rewrite Cmult_0_l. reflexivity.
       assumption. assert(2 ^ (n + 1)=2 * 2 ^ n). 
      rewrite Nat.pow_add_r. rewrite Nat.mul_comm.
      f_equal.  rewrite <-H2. assumption.
      assumption. assert(2 ^ (n + 1)=2 * 2 ^ n). 
      rewrite Nat.pow_add_r. rewrite Nat.mul_comm.
      f_equal.  rewrite <-H2. assumption.
      simpl. unfold Base_vec. simpl. destruct y.
      bdestruct (x =? i + 2 ^ n). rewrite H2.
      assert(i + 2 ^ n= i+ 1* 2^n). lia. rewrite H3.
      rewrite Nat.div_add. rewrite Nat.mod_add.
      rewrite Nat.mod_small. rewrite Nat.div_small.
      simpl. rewrite Nat.eqb_refl. rewrite Cmult_1_l. reflexivity.
      lia. lia. lia. lia. 
      bdestruct (x / 2 ^ n =? 1). 
      bdestruct (x mod 2 ^ n =? i).
      assert(x= 2^n * (x / 2 ^ n)+ x mod 2 ^ n ).
      apply Nat.div_mod_eq. rewrite H3 in H5. 
      rewrite H4 in H5. rewrite Nat.mul_1_r in H5.
      rewrite Nat.add_comm in H5. lia.
       rewrite Cmult_0_r. reflexivity.
      rewrite Cmult_0_l. reflexivity. 
      rewrite Cmult_0_l. reflexivity.
Qed.

(*----------------------the proof of ∑ |𝑖⟩ ⟨𝑖| = 𝐼------------------------------------*)
Local Open Scope nat_scope.
Lemma big_sum_I_i: forall n i, 
i< n -> ∣ i ⟩_ n ×  (adjoint (∣ i ⟩_ n)) =
fun x y => if (x =? i) && (y =? i) && (x<? n) then C1 else C0.
Proof. intros. prep_matrix_equality. unfold Mmult.
      simpl. rewrite Cplus_0_l. 
      bdestruct((x =? i)).  simpl.
      bdestruct((y =? i)).  simpl.
      bdestruct(x<? n). simpl.
      unfold adjoint. rewrite base1. 
      rewrite Cconj_R.
      rewrite Cmult_1_l. reflexivity.
      assumption. intuition.
      unfold adjoint. rewrite base0. 
      rewrite Cconj_R.
      rewrite Cmult_0_r. reflexivity.
      assumption. simpl. 
      rewrite Cmult_0_l. reflexivity.
Qed.

Lemma big_sum_x_y{n:nat}: forall (f:nat-> Matrix n n) x y n_0,
big_sum f n_0 x y= big_sum (fun i=> (f i) x y) n_0 .
Proof. induction n_0. simpl. unfold Zero. reflexivity.
      simpl. unfold Mplus. f_equal. intuition.
Qed.

Local Open Scope nat_scope.
Lemma pow_gt_0: forall n:nat ,
(2^ n >0)%nat .
Proof. induction n. simpl. lia.
      simpl. rewrite Nat.add_0_r. 
      lia.
Qed.

(* ∑ |𝑖⟩ ⟨𝑖| = 𝐼 *)
Lemma  big_sum_I: forall n,
big_sum (fun i : nat => ∣ i ⟩_ (2^n) × ⟨ i ∣_ (2^n)) (2^n)= I (2^n).
Proof. intros. 
       rewrite (big_sum_eq_bounded  _
        (fun i=> fun x y => if (x =? i) && (y =? i) && (x<? 2^n) then C1 else C0)).
        prep_matrix_equality.
        rewrite big_sum_x_y.
        unfold I.  destruct x; destruct y.
        rewrite (big_sum_unique  C1).
        simpl. assert(0 <? 2^ n = true). 
        rewrite Lt_n_i. reflexivity. apply pow_gt_0.
        rewrite H. reflexivity.
        exists 0. split. apply pow_gt_0.
        split. simpl. rewrite Lt_n_i.  reflexivity.
        apply pow_gt_0. intros.
        assert((0 =? x')=false). rewrite Neq_i_j.
        reflexivity. assumption. rewrite H1.
        simpl. reflexivity.
        rewrite big_sum_0. simpl. reflexivity.
        intros. destruct x. simpl. reflexivity. 
        simpl. reflexivity. 
        rewrite big_sum_0. simpl. reflexivity.
        intros. destruct x0. simpl. reflexivity. 
        simpl. bdestruct ((x =? x0) ); reflexivity. 
       simpl. bdestruct (x =? y). simpl. 
       bdestruct (S x <? 2 ^ n). 
       rewrite (big_sum_unique  C1).
        simpl. assert(0 <? 2 ^ n = true). 
        rewrite Lt_n_i. reflexivity. apply pow_gt_0.
        reflexivity.
        exists (S x). split. assumption.
        split.  rewrite Nat.eqb_refl. rewrite H. rewrite Nat.eqb_refl.
        simpl. reflexivity. 
        intros. destruct x'. simpl. reflexivity. 
        simpl.  rewrite Neq_i_j.  rewrite Neq_i_j. reflexivity.
        rewrite <-H. lia. lia.
        rewrite big_sum_0. simpl. reflexivity.
        intros. destruct x0. simpl. reflexivity. 
        simpl. bdestruct ((x =? x0)); bdestruct ((y =? x0));
         reflexivity.
        simpl. 
        rewrite big_sum_0. simpl. reflexivity.
        intros. destruct x0. simpl. reflexivity. 
        simpl.  bdestruct ((x =? x0)); bdestruct ((y =? x0));
        bdestruct ((S x <? 2 ^ n)); try lia; 
         reflexivity.
         intros. apply big_sum_I_i. assumption.
Qed.


(**"Forall_two P A B": a structure that describes the relation P between two lists A and B, 
analogous to the standard "Forall" for one list.**)

Inductive Forall_two{A B:Type}: (A ->B-> Prop)-> (list A) -> (list B) -> Prop:=
|Forall_two_nil: forall P, Forall_two P [] []
|Forall_two_cons: forall (P:A-> B-> Prop) l1h l1t l2h l2t, 
                  P l1h l2h-> Forall_two P l1t l2t ->  Forall_two P (l1h::l1t) (l2h:: l2t).


Lemma Forall_two_length_eq{ A B:Type}: forall P (l1:list A) (l2:list B),
Forall_two P l1 l2 ->
length l1= length l2.
Proof. induction l1; destruct l2; intros; inversion_clear H; try reflexivity.
       simpl. auto.
Qed.


Lemma Forall_two_app{A B:Type}:forall (P:A-> B-> Prop)  (f1: list A) (g1: list B )  (f2: list A) 
  (g2: list B) ,
  (Forall_two P f1 g1)->
  (Forall_two P f2 g2)->
  (Forall_two P (f1++f2) (g1++g2)).
  Proof.  induction f1; destruct g1; simpl; intros; inversion_clear H.
          assumption. 
          econstructor. assumption.
          apply IHf1. intuition. intuition.
Qed.
                  

Lemma Forall_two_Conj{A B:Type }:forall (P Q: A ->B->Prop) (f :list A) (g:list B),
((Forall_two P f g) /\ (Forall_two Q f g))<->
(Forall_two (fun i j=> P i j /\ Q i j) f g).
Proof. induction f; intros; destruct g; split;intros;  try econstructor; inversion_clear H.
       econstructor. econstructor.  
       inversion_clear H0. inversion_clear H1.  
       inversion_clear H0. inversion_clear H1.  
       try split; try assumption. 
       inversion_clear H0. inversion_clear H1.
       apply IHf; split; try assumption. 
       econstructor. apply H0. apply IHf. assumption.
       econstructor. apply H0. apply IHf. assumption.
Qed.

Lemma Forall_two_impli{A B:Type }:forall (P Q : A -> B -> Prop) (f:list A) (g:list B),
(forall i j, P i j -> Q i j)-> 
(Forall_two P f g) ->(Forall_two Q f g).
Proof. induction f; intros; destruct g. econstructor. 
       inversion_clear H0. inversion_clear H0. 
       inversion_clear H0.
      econstructor; try assumption. apply H; try assumption.
       apply IHf. apply H. assumption.
Qed.


Lemma Forall_two_map{A B C:Type }:forall (P : A -> B -> Prop) (Q:A->C->Prop) (f:list A) (g:list B)  (f2: B -> C),
(forall i j, P i j -> Q i (f2 j))-> 
(Forall_two P f g) ->(Forall_two Q f (map (fun i=> f2 i) g)).
Proof. induction f; intros; destruct g; simpl. econstructor. 
       inversion_clear H0. inversion_clear H0. 
       inversion_clear H0.
      econstructor; try assumption. apply H; try assumption.
       apply IHf. apply H. assumption.
Qed.
